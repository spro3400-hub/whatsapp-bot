import makeWASocket, {
  Browsers,
  DisconnectReason,
  fetchLatestBaileysVersion,
  isJidBroadcast,
  isJidNewsletter,
  makeCacheableSignalKeyStore,
  useMultiFileAuthState
} from '@whiskeysockets/baileys';
import express from 'express';
import cron from 'node-cron';
import fs from 'fs';
import path from 'path';
import pino from 'pino';
import QRCode from 'qrcode';

const PORT = Number(process.env.PORT || 3000);
const API_SECRET = (process.env.API_SECRET || '').trim();
const DISCORD_WEBHOOK_URL = (process.env.DISCORD_WEBHOOK_URL || '').trim();
const DISCORD_MENTION = (process.env.DISCORD_MENTION || '').trim();
const DATA_DIR = process.env.DATA_DIR || '/app/auth_info';

const SESSION_DIR = path.join(DATA_DIR, 'wa_session');
const STUDENTS_FILE = path.join(DATA_DIR, 'students.json');
const OPTOUTS_FILE = path.join(DATA_DIR, 'opt_outs.json');
const SENT_LOG_FILE = path.join(DATA_DIR, 'sent_log.json');
const CONFIG_FILE = path.join(DATA_DIR, 'config.json');

fs.mkdirSync(SESSION_DIR, { recursive: true });

const logger = pino({ level: process.env.LOG_LEVEL || 'warn' });

function readJSON(file, fallback) {
  try {
    if (!fs.existsSync(file)) return fallback;
    return JSON.parse(fs.readFileSync(file, 'utf8'));
  } catch {
    return fallback;
  }
}

function writeJSON(file, data) {
  const tmp = `${file}.tmp`;
  fs.writeFileSync(tmp, JSON.stringify(data, null, 2));
  fs.renameSync(tmp, file);
}

let students = readJSON(STUDENTS_FILE, []);
let optOuts = readJSON(OPTOUTS_FILE, []);
let sentLog = readJSON(SENT_LOG_FILE, {});
let config = {
  targetGroupJid: process.env.DEFAULT_GROUP_JID || '',
  testGroupJid: '',
  sendHourIST: Number(process.env.SEND_HOUR_IST ?? 0),
  sendMinuteIST: Number(process.env.SEND_MINUTE_IST ?? 1),
  sendGroupWishes: true,
  sendPersonalDMs: true,
  mentionInGroup: false,
  ...readJSON(CONFIG_FILE, {})
};

let sock = null;
let connectionState = 'starting';
let latestQR = null;
let connectedJid = null;
let lastError = null;
let reconnectTimer = null;
let reconnectAttempts = 0;
let lastErrorBurstAt = 0;
let isBurstRunning = false;
let birthdayJob = null;

const SHORT_MONTHS = ['', 'Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'];

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const randomJitterMs = (min = 4000, max = 12000) => Math.floor(Math.random() * (max - min + 1)) + min;

function normalizePhone(raw) {
  const digits = String(raw || '').replace(/\D/g, '');
  if (digits.length === 12 && digits.startsWith('91')) return digits.slice(2);
  if (digits.length === 11 && digits.startsWith('0')) return digits.slice(1);
  return digits;
}

function normalizeRoom(room) {
  return String(room || '').toUpperCase().replace(/ROOM|-|\s+/g, '');
}

function getBotMentionInfo() {
  const envPhone = normalizePhone(process.env.BOT_MENTION_PHONE || '');
  if (envPhone.length === 10) {
    return { digits: `91${envPhone}`, jid: `91${envPhone}@s.whatsapp.net` };
  }
  const raw = String(connectedJid || sock?.user?.id || '');
  if (!raw || raw.includes('@lid')) return null;
  const digits = raw.split('@')[0].split(':')[0].replace(/\D/g, '');
  if (digits.length < 10) return null;
  return { digits, jid: `${digits}@s.whatsapp.net` };
}

function getStudentMentionInfo(student) {
  const phone = normalizePhone(student?.phone);
  if (phone.length !== 10) return null;
  return { digits: `91${phone}`, jid: `91${phone}@s.whatsapp.net` };
}

function isRoom327B(student) {
  const curr = normalizeRoom(student.allottedClassroom || student.room);
  const prev = normalizeRoom(student.previousClassroom || student.previous_classroom);
  return curr === '115C' || curr === '327B' || prev === '327B';
}

function properName(raw) {
  return String(raw || 'Friend')
    .trim()
    .split(/\s+/)
    .map((t) => (t.length <= 2 ? t.toUpperCase() : t.charAt(0).toUpperCase() + t.slice(1).toLowerCase()))
    .join(' ');
}

function getISTParts(date = new Date()) {
  const parts = new Intl.DateTimeFormat('en-GB', {
    timeZone: 'Asia/Kolkata',
    year: 'numeric',
    month: '2-digit',
    day: '2-digit',
    hour: '2-digit',
    minute: '2-digit',
    hour12: false
  }).formatToParts(date);
  const map = Object.fromEntries(parts.map((p) => [p.type, p.value]));
  return {
    year: Number(map.year),
    month: Number(map.month),
    day: Number(map.day),
    hour: Number(map.hour),
    minute: Number(map.minute),
    isoDate: `${map.year}-${map.month}-${map.day}`
  };
}

function daysUntilBirthday(birthDay, birthMonth, istNow) {
  const todayUTC = Date.UTC(istNow.year, istNow.month - 1, istNow.day);
  let targetUTC = Date.UTC(istNow.year, birthMonth - 1, birthDay);
  if (targetUTC < todayUTC) {
    targetUTC = Date.UTC(istNow.year + 1, birthMonth - 1, birthDay);
  }
  return Math.round((targetUTC - todayUTC) / 86400000);
}

function nextClassmateBirthdayLabel(afterStudent, istNow) {
  const afterIsClassB = isRoom327B(afterStudent);
  const targetRoom = normalizeRoom(afterStudent.allottedClassroom || '115C') || '115C';
  const currentDays = daysUntilBirthday(afterStudent.birthDay, afterStudent.birthMonth, istNow);
  const peers = students
    .filter((s) =>
      s.applicationId !== afterStudent.applicationId &&
      (afterIsClassB ? isRoom327B(s) : normalizeRoom(s.allottedClassroom) === targetRoom) &&
      s.birthDay &&
      s.birthMonth
    )
    .map((s) => ({ ...s, days: daysUntilBirthday(s.birthDay, s.birthMonth, istNow) }))
    .sort((a, b) => a.days - b.days);

  const later = peers.find((p) => p.days > currentDays) || peers[0];
  if (!later) return null;
  return `${later.birthDay} ${SHORT_MONTHS[later.birthMonth]}`;
}

function isOptedOut(student) {
  const appId = String(student.applicationId || '').toUpperCase();
  const phone = normalizePhone(student.phone);
  return optOuts.some((entry) => {
    const matchId = appId && entry.applicationId && entry.applicationId.toUpperCase() === appId;
    const matchPhone = phone.length >= 10 && entry.phone && normalizePhone(entry.phone) === phone;
    return matchId || matchPhone;
  });
}

function addOptOut({ applicationId, phone, name, source = 'whatsapp_dm' }) {
  const normId = String(applicationId || '').toUpperCase();
  const normPhone = normalizePhone(phone);
  const exists = optOuts.some(
    (e) =>
      (normId && e.applicationId?.toUpperCase() === normId) ||
      (normPhone.length >= 10 && normalizePhone(e.phone) === normPhone)
  );
  if (exists) return false;
  optOuts.push({
    applicationId: normId || null,
    phone: normPhone || null,
    name: name || null,
    source,
    timestamp: new Date().toISOString()
  });
  writeJSON(OPTOUTS_FILE, optOuts);
  return true;
}

function removeOptOut({ applicationId, phone }) {
  const normId = String(applicationId || '').toUpperCase();
  const normPhone = normalizePhone(phone);
  const before = optOuts.length;
  optOuts = optOuts.filter((e) => {
    const idHit = normId && e.applicationId?.toUpperCase() === normId;
    const phoneHit = normPhone.length >= 10 && normalizePhone(e.phone) === normPhone;
    return !(idHit || phoneHit);
  });
  if (optOuts.length !== before) {
    writeJSON(OPTOUTS_FILE, optOuts);
    return true;
  }
  return false;
}

async function postDiscordWebhook(payload) {
  if (!DISCORD_WEBHOOK_URL) return;
  for (let attempt = 0; attempt < 3; attempt++) {
    try {
      const res = await fetch(DISCORD_WEBHOOK_URL, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(payload)
      });
      if (res.status === 429) {
        const body = await res.json().catch(() => ({}));
        const waitMs = Math.ceil((Number(body.retry_after || 2) + 0.5) * 1000);
        await sleep(waitMs);
        continue;
      }
      return;
    } catch (err) {
      logger.error({ err }, 'Discord webhook post failed');
      await sleep(1500);
    }
  }
}

async function sendDiscordSinglePing(title, description, color = 0x2ECC71) {
  const content = DISCORD_MENTION ? `${DISCORD_MENTION}` : undefined;
  await postDiscordWebhook({
    content,
    embeds: [{
      title,
      description,
      color,
      timestamp: new Date().toISOString(),
      footer: { text: 'Data Breacher • Railway WA Bot' }
    }]
  });
}

async function sendDiscordErrorBurst(reason, force = false) {
  const now = Date.now();
  if (!force && (isBurstRunning || now - lastErrorBurstAt < 15 * 60 * 1000)) {
    logger.warn({ reason }, 'Skipping duplicate error burst during cooldown');
    return;
  }
  isBurstRunning = true;
  lastErrorBurstAt = now;
  const prefix = DISCORD_MENTION ? `${DISCORD_MENTION} ` : '';
  try {
    for (let i = 1; i <= 10; i++) {
      await postDiscordWebhook({
        content: `${prefix}🚨 **[ALERT ${i}/10] WhatsApp Bot Error**\n${reason}`
      });
      if (i < 10) await sleep(2000);
    }
  } finally {
    isBurstRunning = false;
  }
}

function buildGroupPayload(student, istNow, anonymousOptOut = false) {
  const nextDate = nextClassmateBirthdayLabel(student, istNow);
  const blocks = [];
  const mentions = [];
  const studentMention = anonymousOptOut ? null : getStudentMentionInfo(student);

  if (anonymousOptOut) {
    blocks.push('🎉🎂 *Happy Birthday to a Classmate in CSE-Gen Class B!* 🎂🎉');
    blocks.push(
      'Someone in our class is celebrating their birthday today! 🔒\n_Their name is kept private as requested — still wishing them an awesome year ahead, free 100% attendance 😂, and zero backlogs!_'
    );
  } else {
    const name = properName(student.name);
    const turningAge = student.birthYear ? istNow.year - student.birthYear : null;
    const gender = String(student.gender || '').toUpperCase();

    blocks.push(`🎉🎂 *Happy Birthday ${name}!* 🎂🎉`);

    if (gender === 'FEMALE') {
      blocks.push('Age classified for my own survival 😂');
      const recipient = studentMention ? `@${studentMention.digits}` : 'you';
      if (studentMention) mentions.push(studentMention.jid);
      blocks.push(
        `Wishing ${recipient} an awesome year ahead from *CSE-Gen Class B*! May God bless you with *free 100% attendance* 😂 and zero backlogs. Party is strictly pending — don't try disappearing after class! 🍕🔥`
      );
    } else if (gender === 'MALE') {
      const tag = studentMention ? ` @${studentMention.digits}` : '';
      if (studentMention) mentions.push(studentMention.jid);
      if (turningAge) {
        blocks.push(`Congratulations${tag} on turning *${turningAge}* today! 🥳`);
      } else {
        blocks.push(`Congratulations${tag}! 🥳`);
      }
      blocks.push(
        'Wishing you an awesome year ahead from *CSE-Gen Class B*! May God bless you with *free 100% attendance* 😂 and zero backlogs. Party is strictly pending — don\'t try disappearing after class! 🍕🔥'
      );
    } else {
      const recipient = studentMention ? `@${studentMention.digits}` : 'you';
      if (studentMention) mentions.push(studentMention.jid);
      blocks.push(
        `Wishing ${recipient} an awesome year ahead from *CSE-Gen Class B*! May God bless you with *free 100% attendance* 😂 and zero backlogs. Party is strictly pending — don't try disappearing after class! 🍕🔥`
      );
    }
  }

  if (nextDate) {
    blocks.push(`📅 *The next birthday in our class is coming on:* ${nextDate}\n👀 *Guess the person!*`);
  }

  const bot = getBotMentionInfo();
  const optOutBlock = bot
    ? `_Reply with *NO* in DM of this user to opt out:_\n@${bot.digits}`
    : '_Reply with *NO* in DM of this user to opt out._';
  if (bot && !mentions.includes(bot.jid)) {
    mentions.push(bot.jid);
  }

  blocks.push(
    `🤖 _This is an Automated Custom Application made by SP._\n_Now no one can escape on their birthdays!_\n${optOutBlock}`
  );

  return { text: blocks.join('\n\n'), mentions };
}

function buildPersonalDM(student, istNow) {
  const name = properName(student.name);
  const turningAge = student.birthYear ? istNow.year - student.birthYear : null;
  const blocks = [`🎉🎂 *Happy Birthday ${name}!* 🎂🎉`];

  if (turningAge) {
    blocks.push(`Congratulations on turning *${turningAge}*! 🥳`);
  }

  blocks.push(
    'Wishing you a fantastic day and a great year ahead — Sparsh Bothara. Hope the birthday party treat is already on the menu! 🍕😄'
  );

  blocks.push(
    '🤖 _This is an Automated Custom Application made by SP._\n_Type *NO* to STOP this custom message (personal messaging won\'t be affected)._'
  );

  return blocks.join('\n\n');
}

async function sendHumanLikeMessage(jid, text, mentions = []) {
  if (!sock || connectionState !== 'open') {
    throw new Error('WhatsApp socket is not connected');
  }
  await sock.sendPresenceUpdate('composing', jid).catch(() => {});
  await sleep(1800 + Math.floor(Math.random() * 1400));
  const payload = mentions.length ? { text, mentions } : { text };
  await sock.sendMessage(jid, payload);
  await sock.sendPresenceUpdate('paused', jid).catch(() => {});
}

async function resolveSenderPhoneFromMessage(msg) {
  const candidates = [msg.key?.remoteJidAlt, msg.key?.participantAlt, msg.key?.remoteJid].filter(Boolean);
  for (const jid of candidates) {
    if (String(jid).endsWith('@s.whatsapp.net')) {
      return normalizePhone(String(jid).split('@')[0]);
    }
  }
  const rawJid = msg.key?.remoteJid || '';
  if (rawJid.endsWith('@lid') && sock?.signalRepository?.lidMapping?.getPNForLID) {
    try {
      const pn = await sock.signalRepository.lidMapping.getPNForLID(rawJid);
      if (pn) return normalizePhone(String(pn).split('@')[0]);
    } catch {
      return '';
    }
  }
  return '';
}

function extractText(message) {
  if (!message) return '';
  return (
    message.conversation ||
    message.extendedTextMessage?.text ||
    message.ephemeralMessage?.message?.conversation ||
    message.ephemeralMessage?.message?.extendedTextMessage?.text ||
    ''
  ).trim();
}

async function handleIncomingMessages({ messages, type }) {
  if (type !== 'notify') return;
  for (const msg of messages) {
    try {
      if (!msg.message || msg.key?.fromMe) continue;
      const remoteJid = msg.key?.remoteJid || '';
      if (!remoteJid || remoteJid.endsWith('@g.us') || isJidBroadcast(remoteJid) || isJidNewsletter(remoteJid)) {
        continue;
      }

      const rawText = extractText(msg.message);
      const normalizedCmd = rawText.toLowerCase().replace(/[^a-z\s]/g, '').trim();
      if (!['no', 'stop', 'opt out', 'optout', 'unsubscribe'].includes(normalizedCmd)) {
        continue;
      }

      const senderPhone = await resolveSenderPhoneFromMessage(msg);
      if (!senderPhone || senderPhone.length < 10) continue;

      const matchedStudent = students.find((s) => normalizePhone(s.phone) === senderPhone);
      if (!matchedStudent) continue;

      const newlyAdded = addOptOut({
        applicationId: matchedStudent.applicationId,
        phone: senderPhone,
        name: matchedStudent.name,
        source: 'whatsapp_dm_no'
      });

      const replyText =
        '✅ *You have been opted out.*\n\nYou will no longer receive automated birthday messages, and your name will be kept private in class birthday announcements. Personal messaging is not affected.';

      await sendHumanLikeMessage(remoteJid, replyText);

      if (newlyAdded) {
        await sendDiscordSinglePing(
          '🔒 Student Opted Out via WhatsApp DM',
          `**${properName(matchedStudent.name)}** (\`${matchedStudent.applicationId}\`) replied \`${rawText}\` and has been automatically opted out.`,
          0xF1C40F
        );
      }
    } catch (err) {
      lastError = `Opt-out handler error: ${err.message}`;
      logger.error({ err }, 'Incoming DM opt-out handler failed');
      sendDiscordErrorBurst(lastError).catch(() => {});
    }
  }
}

async function runDailyBirthdayDispatch() {
  const ist = getISTParts();
  const todays = students.filter((s) => s.birthMonth === ist.month && s.birthDay === ist.day);
  if (todays.length === 0) return;

  if (!sock || connectionState !== 'open') {
    lastError = `Birthday dispatch failed on ${ist.isoDate}: WhatsApp is ${connectionState}`;
    await sendDiscordErrorBurst(lastError, true);
    return;
  }

  for (const student of todays) {
    const optedOut = isOptedOut(student);
    const in327B = isRoom327B(student);

    if (config.sendGroupWishes && config.targetGroupJid && in327B) {
      const groupKey = `${ist.isoDate}:${student.applicationId}:group`;
      if (!sentLog[groupKey]) {
        try {
          await sleep(randomJitterMs());
          const { text: groupText, mentions } = buildGroupPayload(student, ist, optedOut);
          await sendHumanLikeMessage(config.targetGroupJid, groupText, mentions);
          sentLog[groupKey] = { at: new Date().toISOString(), anonymous: optedOut };
          writeJSON(SENT_LOG_FILE, sentLog);

          await sendDiscordSinglePing(
            optedOut ? '🔒 Anonymous 327B Birthday Sent' : '🎂 Class Group Birthday Sent',
            optedOut
              ? `Sent privacy-masked birthday announcement for opted-out 327B student (\`${student.applicationId}\`).`
              : `Sent birthday wish for **${properName(student.name)}** to target group.`,
            0x2ECC71
          );
        } catch (err) {
          lastError = `Group send failed for ${student.applicationId}: ${err.message}`;
          await sendDiscordErrorBurst(lastError, true);
        }
      }
    }

    if (config.sendPersonalDMs && !optedOut) {
      const phone = normalizePhone(student.phone);
      const dmKey = `${ist.isoDate}:${student.applicationId}:dm`;
      if (phone.length === 10 && !sentLog[dmKey]) {
        try {
          await sleep(randomJitterMs());
          const dmText = buildPersonalDM(student, ist);
          await sendHumanLikeMessage(`91${phone}@s.whatsapp.net`, dmText);
          sentLog[dmKey] = { at: new Date().toISOString() };
          writeJSON(SENT_LOG_FILE, sentLog);
        } catch (err) {
          lastError = `DM send failed for ${student.applicationId}: ${err.message}`;
          await sendDiscordErrorBurst(lastError, true);
        }
      }
    }
  }
}

async function runDailyHealthCheck() {
  const ist = getISTParts();
  const isHealthy = Boolean(sock && connectionState === 'open' && !lastError);

  if (!isHealthy) {
    const reason = [
      `Time: ${ist.isoDate} ${String(ist.hour).padStart(2, '0')}:${String(ist.minute).padStart(2, '0')} IST`,
      `Socket State: \`${connectionState}\``,
      `Last Error: ${lastError || 'WhatsApp not connected — re-link via /qr or /pair'}`
    ].join('\n');
    await sendDiscordErrorBurst(reason, true);
    return;
  }

  const upcoming327B = students
    .filter((s) => isRoom327B(s) && s.birthDay && s.birthMonth)
    .map((s) => ({ ...s, days: daysUntilBirthday(s.birthDay, s.birthMonth, ist) }))
    .sort((a, b) => a.days - b.days);

  const next = upcoming327B[0];
  const nextLine = next
    ? `${next.birthDay} ${SHORT_MONTHS[next.birthMonth]} (in ${next.days}d) — ${isOptedOut(next) ? 'Opted Out (Privacy Mode)' : properName(next.name)}`
    : 'None synced yet';

  const summary = [
    `✅ **WhatsApp Connected:** \`${connectedJid || 'Active'}\``,
    `👥 **Synced Students:** ${students.length} (Opt-outs: ${optOuts.length})`,
    `🎯 **Target Group:** ${config.targetGroupJid ? 'Configured' : '⚠️ Not set yet'}`,
    `⏰ **Wish Dispatch Time:** ${String(config.sendHourIST).padStart(2, '0')}:${String(config.sendMinuteIST).padStart(2, '0')} IST`,
    `📅 **Next 327B Birthday:** ${nextLine}`
  ].join('\n');

  await sendDiscordSinglePing('🟢 10:00 AM IST Bot Health Check — All Set', summary, 0x2ECC71);
}

function scheduleBirthdayCron() {
  if (birthdayJob) birthdayJob.stop();
  const h = Math.max(0, Math.min(23, Number(config.sendHourIST) || 0));
  const m = Math.max(0, Math.min(59, Number(config.sendMinuteIST) || 0));
  birthdayJob = cron.schedule(
    `${m} ${h} * * *`,
    () => {
      runDailyBirthdayDispatch().catch((err) => {
        lastError = `Cron dispatch crash: ${err.message}`;
        sendDiscordErrorBurst(lastError, true).catch(() => {});
      });
    },
    { timezone: 'Asia/Kolkata' }
  );
  logger.info(`Birthday cron scheduled at ${String(h).padStart(2, '0')}:${String(m).padStart(2, '0')} IST`);
}

cron.schedule(
  '0 10 * * *',
  () => {
    runDailyHealthCheck().catch(() => {});
  },
  { timezone: 'Asia/Kolkata' }
);

let resolvedWaVersion = null;
let consecutive405 = 0;

function clearSessionDir() {
  try {
    fs.rmSync(SESSION_DIR, { recursive: true, force: true });
    fs.mkdirSync(SESSION_DIR, { recursive: true });
  } catch (err) {
    logger.error({ err }, 'Failed clearing session directory');
  }
}

async function resolveWAVersion() {
  try {
    const mod = await import('@whiskeysockets/baileys');
    if (typeof mod.fetchLatestWaWebVersion === 'function') {
      const wa = await mod.fetchLatestWaWebVersion({});
      if (Array.isArray(wa?.version) && wa.version.length === 3) {
        return wa.version;
      }
    }
  } catch (err) {
    logger.warn({ err: err.message }, 'fetchLatestWaWebVersion failed');
  }
  try {
    const latest = await fetchLatestBaileysVersion();
    if (Array.isArray(latest?.version) && latest.version.length === 3) {
      return latest.version;
    }
  } catch (err) {
    logger.warn({ err: err.message }, 'fetchLatestBaileysVersion failed');
  }
  return [2, 3000, 1033893291];
}

async function connectWhatsApp({ wipeSession = false } = {}) {
  clearTimeout(reconnectTimer);
  if (sock) {
    try {
      sock.ev.removeAllListeners();
      sock.end?.();
    } catch {}
    sock = null;
  }
  if (wipeSession) {
    clearSessionDir();
    reconnectAttempts = 0;
    consecutive405 = 0;
    lastError = null;
  }

  latestQR = null;
  connectionState = 'connecting';

  const { state, saveCreds } = await useMultiFileAuthState(SESSION_DIR);
  const version = await resolveWAVersion();
  resolvedWaVersion = version;

  const currentSock = makeWASocket({
    version,
    logger,
    auth: {
      creds: state.creds,
      keys: makeCacheableSignalKeyStore(state.keys, logger)
    },
    browser: Browsers.macOS('Chrome'),
    markOnlineOnConnect: false,
    syncFullHistory: false,
    shouldIgnoreJid: (jid) => isJidBroadcast(jid) || isJidNewsletter(jid)
  });
  sock = currentSock;

  currentSock.ev.on('creds.update', saveCreds);
  currentSock.ev.on('messages.upsert', handleIncomingMessages);

  currentSock.ev.on('connection.update', async (update) => {
    if (sock !== currentSock) return;
    const { connection, lastDisconnect, qr } = update;

    if (qr) {
      latestQR = qr;
      connectionState = 'awaiting_qr';
      consecutive405 = 0;
      lastError = null;
    }

    if (connection === 'open') {
      connectionState = 'open';
      latestQR = null;
      reconnectAttempts = 0;
      consecutive405 = 0;
      lastError = null;
      connectedJid = currentSock.user?.id || 'connected';
      logger.info({ connectedJid, version }, 'WhatsApp connected');
    }

    if (connection === 'close') {
      const statusCode = lastDisconnect?.error?.output?.statusCode;
      const loggedOut = statusCode === DisconnectReason.loggedOut || statusCode === 401;
      connectionState = loggedOut ? 'logged_out' : 'disconnected';
      connectedJid = null;

      if (loggedOut) {
        lastError = `WhatsApp logged out (code ${statusCode}). Clear session & re-link via /qr or /pair.`;
        await sendDiscordErrorBurst(lastError, true);
        return;
      }

      if (statusCode === 405 && !state.creds.registered) {
        consecutive405 += 1;
        if (consecutive405 === 2) {
          logger.warn('Repeated 405 on unregistered session — clearing stale session files');
          clearSessionDir();
        }
      } else {
        consecutive405 = 0;
      }

      reconnectAttempts += 1;
      const delayMs = Math.min(60000, 3000 * Math.pow(2, Math.min(reconnectAttempts, 4)));
      if (reconnectAttempts >= 4) {
        lastError = `WhatsApp disconnected repeatedly (code ${statusCode}, attempt ${reconnectAttempts}).`;
        sendDiscordErrorBurst(lastError).catch(() => {});
      }
      reconnectTimer = setTimeout(() => {
        connectWhatsApp().catch((err) => {
          lastError = `Reconnect exception: ${err.message}`;
          sendDiscordErrorBurst(lastError).catch(() => {});
        });
      }, delayMs);
    }
  });
}

const app = express();
app.use(express.json({ limit: '5mb' }));

function requireAuth(req, res, next) {
  if (!API_SECRET) return res.status(500).json({ error: 'API_SECRET env var not configured' });
  const provided = req.headers['x-api-key'] || req.query.key;
  if (provided !== API_SECRET) return res.sendStatus(403);
  next();
}

app.get('/health', (_req, res) => {
  res.json({ ok: true, connectionState });
});

app.get('/status', requireAuth, (_req, res) => {
  res.json({
    connectionState,
    connectedJid,
    hasQR: Boolean(latestQR),
    waVersion: resolvedWaVersion,
    studentCount: students.length,
    optOutCount: optOuts.length,
    config,
    lastError,
    istNow: getISTParts()
  });
});

app.get('/qr', requireAuth, async (_req, res) => {
  if (connectionState === 'open') {
    return res.send('<html><body style="font-family:system-ui;padding:32px"><h2>✅ WhatsApp Already Connected</h2></body></html>');
  }
  if (!latestQR) {
    return res.send(`<html><head><meta http-equiv="refresh" content="4"></head><body style="font-family:system-ui;padding:32px"><h2>⏳ Waiting for QR…</h2><p>State: <b>${connectionState}</b>${lastError ? `<br/>Error: ${lastError}` : ''}</p><p>Auto-refreshing every 4 seconds…</p></body></html>`);
  }
  const imgDataUrl = await QRCode.toDataURL(latestQR, { width: 340, margin: 2 });
  res.send(`<html><head><meta http-equiv="refresh" content="18"></head><body style="font-family:system-ui;text-align:center;padding:32px"><h2>Scan with WhatsApp → Linked Devices</h2><img src="${imgDataUrl}" /><p>Auto-refreshes every 18s.</p></body></html>`);
});

app.post('/reset-session', requireAuth, async (_req, res) => {
  try {
    await connectWhatsApp({ wipeSession: true });
    res.json({ ok: true, connectionState });
  } catch (err) {
    res.status(500).json({ error: err.message });
  }
});

app.post('/pair', requireAuth, async (req, res) => {
  try {
    if (connectionState === 'open') {
      return res.status(409).json({ error: 'WhatsApp is already connected' });
    }
    const raw = req.body?.phone || req.body?.phoneNumber || req.query?.phone || '';
    let digits = String(raw).replace(/\D/g, '');
    if (digits.length === 10) digits = `91${digits}`;
    if (digits.length < 11) {
      return res.status(400).json({ error: 'Enter a valid 10-digit Indian phone number (or include country code).' });
    }

    if (!sock || !latestQR) {
      await connectWhatsApp({ wipeSession: true });
      const deadline = Date.now() + 12000;
      while (!latestQR && connectionState !== 'open' && Date.now() < deadline) {
        await sleep(400);
      }
    }

    if (connectionState === 'open') {
      return res.status(409).json({ error: 'WhatsApp is already connected' });
    }
    if (!sock || !latestQR) {
      return res.status(503).json({
        error: lastError || `WhatsApp socket not ready (${connectionState}). Wait 5s and retry.`
      });
    }

    const rawCode = await sock.requestPairingCode(digits);
    const formatted = rawCode?.match(/.{1,4}/g)?.join('-') || rawCode;
    res.json({ ok: true, code: formatted, pairingCode: formatted, rawCode, phone: digits });
  } catch (err) {
    lastError = `Pairing failed: ${err.message}`;
    res.status(500).json({ error: err.message });
  }
});

app.post('/tts', requireAuth, async (req, res) => {
  try {
    const text = String(req.body?.text || '').trim().slice(0, 600);
    if (!text) return res.status(400).json({ error: 'Missing text' });

    if (process.env.OPENAI_API_KEY) {
      const ttsRes = await fetch('https://api.openai.com/v1/audio/speech', {
        method: 'POST',
        headers: {
          Authorization: `Bearer ${process.env.OPENAI_API_KEY}`,
          'Content-Type': 'application/json'
        },
        body: JSON.stringify({
          model: process.env.OPENAI_TTS_MODEL || 'gpt-4o-mini-tts',
          voice: process.env.OPENAI_TTS_VOICE || 'coral',
          input: text,
          response_format: 'mp3'
        })
      });
      if (ttsRes.ok) {
        const buf = Buffer.from(await ttsRes.arrayBuffer());
        res.setHeader('Content-Type', 'audio/mpeg');
        return res.send(buf);
      }
    }

    if (process.env.ELEVENLABS_API_KEY && process.env.ELEVENLABS_VOICE_ID) {
      const elRes = await fetch(
        `https://api.elevenlabs.io/v1/text-to-speech/${process.env.ELEVENLABS_VOICE_ID}`,
        {
          method: 'POST',
          headers: {
            'xi-api-key': process.env.ELEVENLABS_API_KEY,
            'Content-Type': 'application/json',
            Accept: 'audio/mpeg'
          },
          body: JSON.stringify({ text, model_id: 'eleven_flash_v2_5' })
        }
      );
      if (elRes.ok) {
        const buf = Buffer.from(await elRes.arrayBuffer());
        res.setHeader('Content-Type', 'audio/mpeg');
        return res.send(buf);
      }
    }

    const { MsEdgeTTS, OUTPUT_FORMAT } = await import('msedge-tts');
    const candidateVoices = [
      process.env.EDGE_TTS_VOICE || 'en-IN-NeerjaExpressiveNeural',
      'en-IN-NeerjaNeural',
      'en-IN-PrabhatNeural'
    ];

    for (const voiceName of candidateVoices) {
      const tts = new MsEdgeTTS();
      try {
        await tts.setMetadata(voiceName, OUTPUT_FORMAT.AUDIO_24KHZ_48KBITRATE_MONO_MP3);
        const streamOrObj = tts.toStream(text);
        const audioStream = streamOrObj?.audioStream || streamOrObj;
        const chunks = [];
        for await (const chunk of audioStream) {
          chunks.push(Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk));
        }
        const mp3 = Buffer.concat(chunks);
        if (mp3.length > 256) {
          res.setHeader('Content-Type', 'audio/mpeg');
          return res.send(mp3);
        }
      } catch (voiceErr) {
        logger.warn({ voiceName, err: voiceErr.message }, 'Edge TTS voice fallback');
      } finally {
        try { tts.close?.(); } catch {}
      }
    }

    return res.status(502).json({ error: 'All TTS backends unavailable' });
  } catch (err) {
    res.status(500).json({ error: err.message });
  }
});

app.get('/groups', requireAuth, async (_req, res) => {
  try {
    if (!sock || connectionState !== 'open') {
      return res.status(503).json({ error: 'WhatsApp not connected' });
    }
    const groups = await sock.groupFetchAllParticipating();
    const list = Object.values(groups)
      .map((g) => ({ id: g.id, name: g.subject, size: g.participants?.length || 0 }))
      .sort((a, b) => a.name.localeCompare(b.name));
    res.json(list);
  } catch (err) {
    res.status(500).json({ error: err.message });
  }
});

app.post('/sync', requireAuth, (req, res) => {
  if (Array.isArray(req.body.students)) {
    students = req.body.students;
    writeJSON(STUDENTS_FILE, students);
  }
  if (Array.isArray(req.body.optOutApplicationIds)) {
    const appSet = new Set(req.body.optOutApplicationIds.map((x) => String(x).toUpperCase()));
    const dmOptOuts = optOuts.filter((e) => e.source === 'whatsapp_dm_no');
    const merged = [...dmOptOuts];
    for (const appId of appSet) {
      if (!merged.some((m) => m.applicationId?.toUpperCase() === appId)) {
        const match = students.find((s) => String(s.applicationId).toUpperCase() === appId);
        merged.push({
          applicationId: appId,
          phone: match ? normalizePhone(match.phone) : null,
          name: match?.name || null,
          source: 'ios_app',
          timestamp: new Date().toISOString()
        });
      }
    }
    optOuts = merged;
    writeJSON(OPTOUTS_FILE, optOuts);
  }
  if (req.body.config && typeof req.body.config === 'object') {
    config = { ...config, ...req.body.config };
    writeJSON(CONFIG_FILE, config);
    scheduleBirthdayCron();
  }
  res.json({
    ok: true,
    studentCount: students.length,
    optOutCount: optOuts.length,
    optOuts,
    config
  });
});

app.get('/opt-outs', requireAuth, (_req, res) => {
  res.json({ optOuts });
});

app.post('/opt-outs', requireAuth, (req, res) => {
  const { action, applicationId, phone, name } = req.body || {};
  if (action === 'remove') {
    removeOptOut({ applicationId, phone });
  } else {
    addOptOut({ applicationId, phone, name, source: 'ios_app' });
  }
  res.json({ ok: true, optOuts });
});

app.post('/health-check', requireAuth, async (_req, res) => {
  await runDailyHealthCheck();
  res.json({ ok: true, connectionState });
});

app.post('/test-send', requireAuth, async (req, res) => {
  try {
    if (!sock || connectionState !== 'open') {
      return res.status(503).json({ error: 'WhatsApp not connected' });
    }
    const { mode = 'group', targetJid, sampleStudent } = req.body || {};
    const ist = getISTParts();
    const stu = sampleStudent || {
      applicationId: 'TEST001',
      name: 'Test Classmate',
      gender: 'MALE',
      birthDay: ist.day,
      birthMonth: ist.month,
      birthYear: ist.year - 19,
      allottedClassroom: '327B'
    };

    const dest = targetJid || config.testGroupJid || config.targetGroupJid;
    if (!dest) return res.status(400).json({ error: 'Provide targetJid or set testGroupJid' });

    const payload =
      mode === 'dm'
        ? { text: buildPersonalDM(stu, ist), mentions: [] }
        : buildGroupPayload(stu, ist, mode === 'group_anonymous');

    await sendHumanLikeMessage(dest, payload.text, payload.mentions);
    res.json({ ok: true, mode, dest, preview: payload.text });
  } catch (err) {
    lastError = `Test send failed: ${err.message}`;
    await sendDiscordErrorBurst(lastError, true);
    res.status(500).json({ error: err.message });
  }
});
app.post('/send-message', requireAuth, async (req, res) => {
  try {
    if (!sock || connectionState !== 'open') {
      return res.status(503).json({ error: 'WhatsApp not connected' });
    }
    const rawPhone = normalizePhone(req.body?.phone);
    const text = String(req.body?.text || '').trim();
    const recipientName = String(req.body?.recipientName || '').trim();

    if (rawPhone.length < 10) {
      return res.status(400).json({ error: 'Valid 10-digit phone required' });
    }
    if (!text || text.length > 1000) {
      return res.status(400).json({ error: 'Message must be 1–1000 characters' });
    }

    const jid = `91${rawPhone}@s.whatsapp.net`;
    await sendHumanLikeMessage(jid, text);

    sendDiscordSinglePing(
      '📨 Voice DM Sent via Railway Bot',
      `To: **${recipientName || rawPhone}**\nMessage: \`${text.slice(0, 180)}\``,
      0x3498DB
    ).catch(() => {});

    res.json({ ok: true, to: jid });
  } catch (err) {
    lastError = `Voice DM failed: ${err.message}`;
    res.status(500).json({ error: err.message });
  }
});
app.post('/send-group', requireAuth, async (req, res) => {
  try {
    if (!sock || connectionState !== 'open') {
      return res.status(503).json({ error: 'WhatsApp not connected' });
    }
    const groupJid = String(req.body?.groupJid || '').trim();
    const text = String(req.body?.text || '').trim();
    if (!groupJid.endsWith('@g.us') || !text) {
      return res.status(400).json({ error: 'Valid groupJid and text required' });
    }
    await sendHumanLikeMessage(groupJid, text);
    res.json({ ok: true });
  } catch (err) {
    res.status(500).json({ error: err.message });
  }
});

app.post('/tts', requireAuth, async (req, res) => {
  try {
    const text = String(req.body?.text || '').trim().slice(0, 500);
    if (!text) return res.status(400).json({ error: 'Missing text' });

    if (process.env.OPENAI_API_KEY) {
      const ttsRes = await fetch('https://api.openai.com/v1/audio/speech', {
        method: 'POST',
        headers: {
          Authorization: `Bearer ${process.env.OPENAI_API_KEY}`,
          'Content-Type': 'application/json'
        },
        body: JSON.stringify({
          model: process.env.OPENAI_TTS_MODEL || 'gpt-4o-mini-tts',
          voice: process.env.OPENAI_TTS_VOICE || 'coral',
          input: text,
          response_format: 'mp3'
        })
      });
      if (!ttsRes.ok) {
        return res.status(502).json({ error: `OpenAI TTS HTTP ${ttsRes.status}` });
      }
      const buf = Buffer.from(await ttsRes.arrayBuffer());
      res.setHeader('Content-Type', 'audio/mpeg');
      return res.send(buf);
    }

    if (process.env.ELEVENLABS_API_KEY && process.env.ELEVENLABS_VOICE_ID) {
      const elRes = await fetch(
        `https://api.elevenlabs.io/v1/text-to-speech/${process.env.ELEVENLABS_VOICE_ID}`,
        {
          method: 'POST',
          headers: {
            'xi-api-key': process.env.ELEVENLABS_API_KEY,
            'Content-Type': 'application/json',
            Accept: 'audio/mpeg'
          },
          body: JSON.stringify({
            text,
            model_id: 'eleven_flash_v2_5'
          })
        }
      );
      if (!elRes.ok) {
        return res.status(502).json({ error: `ElevenLabs HTTP ${elRes.status}` });
      }
      const buf = Buffer.from(await elRes.arrayBuffer());
      res.setHeader('Content-Type', 'audio/mpeg');
      return res.send(buf);
    }

    return res.status(501).json({ error: 'No cloud TTS API key configured on Railway' });
  } catch (err) {
    res.status(500).json({ error: err.message });
  }
});

process.on('unhandledRejection', (err) => {
  lastError = `Unhandled rejection: ${err?.message || String(err)}`;
  sendDiscordErrorBurst(lastError).catch(() => {});
});

process.on('uncaughtException', (err) => {
  lastError = `Uncaught exception: ${err.message}`;
  sendDiscordErrorBurst(lastError).catch(() => {});
});

scheduleBirthdayCron();
connectWhatsApp().catch((err) => {
  lastError = `Boot connection error: ${err.message}`;
  sendDiscordErrorBurst(lastError, true).catch(() => {});
});

app.listen(PORT, () => {
  logger.info(`Railway WhatsApp bot listening on port ${PORT}`);
});