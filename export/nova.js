// src/langs/js/stage-host.ts
var EFFECTS = ["color", "fisheye", "whirl", "pixelate", "mosaic", "brightness", "ghost"];
function clampEffect(name, v4) {
  if (name === "ghost") return Math.max(0, Math.min(100, v4));
  if (name === "brightness") return Math.max(-100, Math.min(100, v4));
  return v4;
}
function clampSoundFx(name, v4) {
  if (name === "pitch") return Math.max(-360, Math.min(360, v4));
  if (name === "pan") return Math.max(-100, Math.min(100, v4));
  return Math.max(0, Math.min(100, v4));
}
function rgbOf(c) {
  if (typeof c === "number") return [c >> 16 & 255, c >> 8 & 255, c & 255];
  const s = String(c ?? "").trim();
  const hex = /^#?([0-9a-f]{6})$/i.exec(s) ?? /^#?([0-9a-f]{3})$/i.exec(s);
  if (hex) {
    const h = hex[1].length === 3 ? [...hex[1]].map((x) => x + x).join("") : hex[1];
    return [parseInt(h.slice(0, 2), 16), parseInt(h.slice(2, 4), 16), parseInt(h.slice(4, 6), 16)];
  }
  const parts2 = s.split(/[\s,]+/).map(Number);
  if (parts2.length >= 3 && parts2.slice(0, 3).every((n2) => Number.isFinite(n2))) return [parts2[0], parts2[1], parts2[2]].map((n2) => Math.max(0, Math.min(255, Math.round(n2))));
  const n = Number(s);
  return Number.isFinite(n) ? rgbOf(n) : [0, 0, 0];
}
function penColourOf(c) {
  const [r, g, b] = rgbOf(c).map((x) => x / 255);
  const max = Math.max(r, g, b), min = Math.min(r, g, b), d = max - min;
  let h = 0;
  if (d) h = max === r ? (g - b) / d % 6 : max === g ? (b - r) / d + 2 : (r - g) / d + 4;
  return { hue: (h * 60 + 360) % 360 / 360 * 100, saturation: max ? d / max * 100 : 0, brightness: max * 100 };
}
function penRgba(p) {
  const h = (p.hue % 100 + 100) % 100 / 100 * 6, s = Math.max(0, Math.min(1, p.saturation / 100)), v4 = Math.max(0, Math.min(1, p.brightness / 100));
  const i = Math.floor(h), f = h - i, a = v4 * (1 - s), b = v4 * (1 - s * f), c = v4 * (1 - s * (1 - f));
  const [r, g, bl] = [[v4, c, a], [b, v4, a], [a, v4, c], [a, b, v4], [c, a, v4], [v4, a, b]][i % 6];
  return [r, g, bl, 1 - Math.max(0, Math.min(100, p.transparency)) / 100];
}

// src/runtime/crypto-native.ts
var utf8 = new TextEncoder();
var fromUtf8 = (bytes) => new TextDecoder().decode(bytes).replace(/�/g, "?");
var hex32 = (w) => (w >>> 0).toString(16).padStart(8, "0");
var hexBytes = (bytes) => [...bytes].map((b) => b.toString(16).padStart(2, "0")).join("");
function pad(bytes, littleEndian) {
  const len = Math.ceil((bytes.length + 9) / 64) * 64;
  const out2 = new Uint8Array(len);
  out2.set(bytes);
  out2[bytes.length] = 128;
  const view = new DataView(out2.buffer);
  const bits = bytes.length * 8;
  const hi = Math.floor(bits / 2 ** 32), lo = bits >>> 0;
  if (littleEndian) {
    view.setUint32(len - 8, lo, true);
    view.setUint32(len - 4, hi, true);
  } else {
    view.setUint32(len - 8, hi);
    view.setUint32(len - 4, lo);
  }
  return view;
}
var rotr = (x, n) => x >>> n | x << 32 - n;
var rotl = (x, n) => x << n | x >>> 32 - n;
var K256 = new Uint32Array([
  1116352408,
  1899447441,
  3049323471,
  3921009573,
  961987163,
  1508970993,
  2453635748,
  2870763221,
  3624381080,
  310598401,
  607225278,
  1426881987,
  1925078388,
  2162078206,
  2614888103,
  3248222580,
  3835390401,
  4022224774,
  264347078,
  604807628,
  770255983,
  1249150122,
  1555081692,
  1996064986,
  2554220882,
  2821834349,
  2952996808,
  3210313671,
  3336571891,
  3584528711,
  113926993,
  338241895,
  666307205,
  773529912,
  1294757372,
  1396182291,
  1695183700,
  1986661051,
  2177026350,
  2456956037,
  2730485921,
  2820302411,
  3259730800,
  3345764771,
  3516065817,
  3600352804,
  4094571909,
  275423344,
  430227734,
  506948616,
  659060556,
  883997877,
  958139571,
  1322822218,
  1537002063,
  1747873779,
  1955562222,
  2024104815,
  2227730452,
  2361852424,
  2428436474,
  2756734187,
  3204031479,
  3329325298
]);
function sha256(text2) {
  const m = pad(utf8.encode(text2), false);
  const H = new Uint32Array([1779033703, 3144134277, 1013904242, 2773480762, 1359893119, 2600822924, 528734635, 1541459225]);
  const W = new Uint32Array(64);
  for (let off = 0; off < m.byteLength; off += 64) {
    for (let j = 0; j < 16; j++) W[j] = m.getUint32(off + j * 4);
    for (let j = 16; j < 64; j++) {
      const a2 = W[j - 15], b2 = W[j - 2];
      W[j] = W[j - 16] + (rotr(a2, 7) ^ rotr(a2, 18) ^ a2 >>> 3) + W[j - 7] + (rotr(b2, 17) ^ rotr(b2, 19) ^ b2 >>> 10);
    }
    let [a, b, c, d, e, f, g, h] = H;
    for (let j = 0; j < 64; j++) {
      const t1 = h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + (e & f ^ ~e & g) + K256[j] + W[j] >>> 0;
      const t2 = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + (a & b ^ a & c ^ b & c) >>> 0;
      h = g;
      g = f;
      f = e;
      e = d + t1 >>> 0;
      d = c;
      c = b;
      b = a;
      a = t1 + t2 >>> 0;
    }
    [a, b, c, d, e, f, g, h].forEach((x, k) => {
      H[k] = H[k] + x;
    });
  }
  return [...H].map(hex32).join("");
}
function sha1(text2) {
  const m = pad(utf8.encode(text2), false);
  const H = new Uint32Array([1732584193, 4023233417, 2562383102, 271733878, 3285377520]);
  const W = new Uint32Array(80);
  for (let off = 0; off < m.byteLength; off += 64) {
    for (let j = 0; j < 16; j++) W[j] = m.getUint32(off + j * 4);
    for (let j = 16; j < 80; j++) W[j] = rotl(W[j - 3] ^ W[j - 8] ^ W[j - 14] ^ W[j - 16], 1);
    let [a, b, c, d, e] = H;
    for (let j = 0; j < 80; j++) {
      const [f, k] = j < 20 ? [b & c | ~b & d, 1518500249] : j < 40 ? [b ^ c ^ d, 1859775393] : j < 60 ? [b & c | b & d | c & d, 2400959708] : [b ^ c ^ d, 3395469782];
      const t = rotl(a, 5) + f + e + k + W[j] >>> 0;
      e = d;
      d = c;
      c = rotl(b, 30) >>> 0;
      b = a;
      a = t;
    }
    [a, b, c, d, e].forEach((x, k) => {
      H[k] = H[k] + x;
    });
  }
  return [...H].map(hex32).join("");
}
var MD5_K = Array.from({ length: 64 }, (_, i) => Math.floor(Math.abs(Math.sin(i + 1)) * 2 ** 32) >>> 0);
var MD5_S = [[7, 12, 17, 22], [5, 9, 14, 20], [4, 11, 16, 23], [6, 10, 15, 21]].flatMap((four) => [...four, ...four, ...four, ...four]);
function md5(text2) {
  const m = pad(utf8.encode(text2), true);
  const H = new Uint32Array([1732584193, 4023233417, 2562383102, 271733878]);
  for (let off = 0; off < m.byteLength; off += 64) {
    const M2 = Array.from({ length: 16 }, (_, k) => m.getUint32(off + k * 4, true));
    let [a, b, c, d] = H;
    for (let j = 0; j < 64; j++) {
      const [f, g] = j < 16 ? [d ^ b & (c ^ d), j] : j < 32 ? [c ^ d & (b ^ c), (5 * j + 1) % 16] : j < 48 ? [b ^ c ^ d, (3 * j + 5) % 16] : [c ^ (b | ~d), 7 * j % 16];
      const x = f + a + MD5_K[j] + M2[g] >>> 0;
      a = d;
      d = c;
      c = b;
      b = b + rotl(x, MD5_S[j]) >>> 0;
    }
    [a, b, c, d].forEach((x, k) => {
      H[k] = H[k] + x;
    });
  }
  const out2 = new DataView(new ArrayBuffer(16));
  H.forEach((w, k) => out2.setUint32(k * 4, w, true));
  return hexBytes(new Uint8Array(out2.buffer));
}
var CRC_TABLE = Array.from({ length: 256 }, (_, n) => {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 3988292384 ^ c >>> 1 : c >>> 1;
  return c >>> 0;
});
function crc32(text2) {
  let c = 4294967295;
  for (const b of utf8.encode(text2)) c = CRC_TABLE[(c ^ b) & 255] ^ c >>> 8;
  return hex32(~c);
}
function fnv1a(text2) {
  let h = 2166136261;
  for (const b of utf8.encode(text2)) h = Math.imul(h ^ b, 16777619);
  return hex32(h);
}
var shiftLetter = (ch, k) => {
  const code = ch.charCodeAt(0);
  const base = code >= 65 && code <= 90 ? 65 : code >= 97 && code <= 122 ? 97 : -1;
  if (ch.length !== 1 || base < 0) return null;
  return String.fromCharCode(base + ((code - base + k) % 26 + 26) % 26);
};
function caesar(text2, n) {
  const k = Math.round(Number(n) || 0);
  return [...text2].map((ch) => shiftLetter(ch, k) ?? ch).join("");
}
function vigenere(text2, key, dir) {
  const keys = [...key.toLowerCase()].filter((ch) => /^[a-z]$/.test(ch)).map((ch) => ch.charCodeAt(0) - 97);
  if (!keys.length) return text2;
  const d = Number(dir) < 0 ? -1 : 1;
  let j = 0;
  return [...text2].map((ch) => {
    const out2 = shiftLetter(ch, d * keys[j % keys.length]);
    if (out2 === null) return ch;
    j++;
    return out2;
  }).join("");
}
function xorhex(text2, key) {
  const k = utf8.encode(key);
  return hexBytes([...utf8.encode(text2)].map((b, i) => k.length ? b ^ k[i % k.length] : b));
}
function unxorhex(hex, key) {
  const k = utf8.encode(key);
  const out2 = [];
  for (let i = 0; i + 1 < hex.length; i += 2) {
    const pair = hex.slice(i, i + 2);
    if (!/^[0-9a-f]{2}$/i.test(pair)) continue;
    const b = parseInt(pair, 16);
    out2.push(k.length ? b ^ k[out2.length % k.length] : b);
  }
  return fromUtf8(Uint8Array.from(out2));
}

// src/model/model.ts
function prim(type, value, refId) {
  return refId === void 0 ? { kind: "prim", type, value } : { kind: "prim", type, value, refId };
}
function block(opcode, inputs = {}, fields = {}, extra = {}) {
  return { kind: "block", opcode, inputs, fields, shadow: false, next: null, ...extra };
}
function shadowInput(node) {
  return { block: node, shadow: node };
}
function coveredInput(node, shadow) {
  return { block: node, shadow };
}

// src/sb3/raw.ts
var PrimType = {
  MATH_NUM: 4,
  POSITIVE_NUM: 5,
  WHOLE_NUM: 6,
  INTEGER_NUM: 7,
  ANGLE_NUM: 8,
  COLOR_PICKER: 9,
  TEXT: 10,
  BROADCAST: 11,
  VAR: 12,
  LIST: 13
};

// src/model/scratch.ts
var varReporter = (v4) => prim(PrimType.VAR, v4.name, v4.id);
function valueInput(v4, shadowType = PrimType.TEXT) {
  if (typeof v4 === "object" && v4.kind === "prim" && v4.type <= PrimType.TEXT) return shadowInput(prim(shadowType, v4.value));
  if (typeof v4 === "object") return coveredInput(v4, prim(shadowType, ""));
  return shadowInput(prim(shadowType, String(v4)));
}
var numInput = (v4) => valueInput(v4, PrimType.MATH_NUM);
var intInput = (v4) => valueInput(v4, PrimType.INTEGER_NUM);
var boolInput = (b) => ({ block: b, shadow: null });
var stackInput = (first) => ({ block: first, shadow: null });
function stack(blocks) {
  for (let i = 0; i < blocks.length - 1; i++) lastOf(blocks[i]).next = blocks[i + 1];
  return blocks[0] ?? null;
}
function lastOf(b) {
  let cur = b;
  while (cur.next) cur = cur.next;
  return cur;
}
var setVariable = (v4, value) => block("data_setvariableto", { VALUE: valueInput(value) }, { VARIABLE: { value: v4.name, id: v4.id } });
var changeVariable = (v4, by) => block("data_changevariableby", { VALUE: numInput(by) }, { VARIABLE: { value: v4.name, id: v4.id } });

// src/compiler/opcodes.ts
var SB = {
  /** A call to a custom block used as a reporter. Same mutation/inputs as procedures_call. */
  CALL_REPORTER: "sb_call_reporter",
  /** `return (VALUE)` inside a custom block. VALUE is optional. */
  RETURN: "sb_return",
  /** A true/false checkbox sitting in an empty boolean slot. Field VALUE is TRUE or FALSE. */
  BOOL_TOGGLE: "sb_bool",
  /** Growing blocks (− / + buttons). Mutation `items` = number of operands. */
  JOIN_N: "sb_join_n",
  // inputs S0..: join them all
  MATH_N: "sb_math_n",
  // inputs N0.., fields OP1.. (+ - * / // mod **)
  COMPARE_N: "sb_compare_n",
  // inputs V0.., fields CMP1.. (< > = ≤ ≥ ≠): a < b < c
  LOGIC_N: "sb_logic_n",
  // inputs B0.., fields LOG1.. (and or xor)
  /** Growing if: inputs COND0.., SUBSTACK0.., SUBSTACK_ELSE; mutation `elseifs` (count) and `else` ("true"/"false"). */
  IF_N: "sb_if_n",
  /** `go to layer (NUM)`: 1 is the back. */
  GOTO_LAYER: "sb_looks_gotolayer",
  /** `visible?` for the sprite running it. */
  VISIBLE: "sb_looks_visible",
  /** `wait (DURATION) seconds or until <CONDITION>` */
  WAIT_OR_UNTIL: "sb_wait_or_until",
  /** `run branch [BRANCH]`: inside a function with branches, the blocks given for that branch run here. */
  RUN_BRANCH: "sb_run_branch"
};

// src/build/blocks.ts
function callInputs(proc, args) {
  const inputs = {};
  args.forEach((a, i) => {
    const id = proc.argIds[i];
    inputs[id] = proc.argKinds[i] === "b" ? boolInput(a) : valueInput(a);
  });
  return inputs;
}
var callMutation = (proc) => ({
  tagName: "mutation",
  children: [],
  proccode: proc.proccode,
  argumentids: JSON.stringify(proc.argIds),
  warp: String(proc.warp)
});
var callR = (proc, args = []) => block(SB.CALL_REPORTER, callInputs(proc, args), {}, { mutation: callMutation(proc) });
var ret = (value) => block(SB.RETURN, value === void 0 ? {} : { VALUE: valueInput(value) });
var op2 = (opcode, a, b, num4) => (x, y) => block(opcode, { [a]: num4 ? numInput(x) : valueInput(x), [b]: num4 ? numInput(y) : valueInput(y) });
var add = op2("operator_add", "NUM1", "NUM2", true);
var sub = op2("operator_subtract", "NUM1", "NUM2", true);
var mul = op2("operator_multiply", "NUM1", "NUM2", true);
var div = op2("operator_divide", "NUM1", "NUM2", true);
var mod = op2("operator_mod", "NUM1", "NUM2", true);
var lt = op2("operator_lt", "OPERAND1", "OPERAND2", false);
var gt = op2("operator_gt", "OPERAND1", "OPERAND2", false);
var eq = op2("operator_equals", "OPERAND1", "OPERAND2", false);
var join = op2("operator_join", "STRING1", "STRING2", false);
var and = (a, b) => block("operator_and", { OPERAND1: boolInput(a), OPERAND2: boolInput(b) });
var or = (a, b) => block("operator_or", { OPERAND1: boolInput(a), OPERAND2: boolInput(b) });
var not = (a) => block("operator_not", { OPERAND: boolInput(a) });
var substack = (body) => {
  const first = stack(body);
  return first ? { SUBSTACK: stackInput(first) } : {};
};
var ifThen = (cond, body) => block("control_if", { CONDITION: boolInput(cond), ...substack(body) });
var ifElse = (cond, then, otherwise) => {
  const b = block("control_if_else", { CONDITION: boolInput(cond), ...substack(then) });
  const second = stack(otherwise);
  if (second) b.inputs.SUBSTACK2 = stackInput(second);
  return b;
};
var repeat = (times, body) => block("control_repeat", { TIMES: valueInput(times, PrimType.WHOLE_NUM), ...substack(body) });
var repeatUntil = (cond, body) => block("control_repeat_until", { CONDITION: boolInput(cond), ...substack(body) });
var mathop = (op, x) => block("operator_mathop", { NUM: numInput(x) }, { OPERATOR: { value: op } });
var round = (x) => block("operator_round", { NUM: numInput(x) });
var letterOf = (i, s) => block("operator_letter_of", { LETTER: valueInput(i, PrimType.WHOLE_NUM), STRING: valueInput(s) });
var lengthOf = (s) => block("operator_length", { STRING: valueInput(s) });
var contains = (a, b) => block("operator_contains", { STRING1: valueInput(a), STRING2: valueInput(b) });
var itemNumOf = (list, item) => block("data_itemnumoflist", { ITEM: valueInput(item) }, { LIST: { value: list.name, id: list.id } });
var itemOf = (list, index) => block("data_itemoflist", { INDEX: intInput(index) }, { LIST: { value: list.name, id: list.id } });

// src/compiler/passes/crypto.ts
var CRYPTO = {
  /** Field ALGO: SHA-256, SHA-1, MD5, CRC32. */
  HASH: "sb_crypto_hash",
  /** FNV-1a, 32 bits, as 8 hex digits. */
  QUICK_HASH: "sb_crypto_quickhash",
  /** Caesar: shift letters of A by B. */
  SHIFT: "sb_crypto_shift",
  /** Vigenère: field MODE (encode, decode); A text, B key. */
  VIGENERE: "sb_crypto_vigenere",
  /** XOR A with key B, as hex; and back. */
  XOR: "sb_crypto_xor",
  UNXOR: "sb_crypto_unxor"
};
var CRYPTO_INPUTS = {
  [CRYPTO.HASH]: ["A"],
  [CRYPTO.QUICK_HASH]: ["A"],
  [CRYPTO.SHIFT]: ["A", "B"],
  [CRYPTO.VIGENERE]: ["A", "B"],
  [CRYPTO.XOR]: ["A", "B"],
  [CRYPTO.UNXOR]: ["A", "B"]
};
var T32 = 4294967296;
var ONES = 4294967295;
var NIB_OPS = [];
for (const f of [(a, b) => a & b, (a, b) => a | b, (a, b) => a ^ b]) {
  for (let a = 0; a < 16; a++) for (let b = 0; b < 16; b++) NIB_OPS.push(String(f(a, b)));
}
var SHA256_K = [
  1116352408,
  1899447441,
  3049323471,
  3921009573,
  961987163,
  1508970993,
  2453635748,
  2870763221,
  3624381080,
  310598401,
  607225278,
  1426881987,
  1925078388,
  2162078206,
  2614888103,
  3248222580,
  3835390401,
  4022224774,
  264347078,
  604807628,
  770255983,
  1249150122,
  1555081692,
  1996064986,
  2554220882,
  2821834349,
  2952996808,
  3210313671,
  3336571891,
  3584528711,
  113926993,
  338241895,
  666307205,
  773529912,
  1294757372,
  1396182291,
  1695183700,
  1986661051,
  2177026350,
  2456956037,
  2730485921,
  2820302411,
  3259730800,
  3345764771,
  3516065817,
  3600352804,
  4094571909,
  275423344,
  430227734,
  506948616,
  659060556,
  883997877,
  958139571,
  1322822218,
  1537002063,
  1747873779,
  1955562222,
  2024104815,
  2227730452,
  2361852424,
  2428436474,
  2756734187,
  3204031479,
  3329325298
];
var SHA256_H = [1779033703, 3144134277, 1013904242, 2773480762, 1359893119, 2600822924, 528734635, 1541459225];
var SHA1_H = [1732584193, 4023233417, 2562383102, 271733878, 3285377520];
var MD5_K2 = Array.from({ length: 64 }, (_, i) => Math.floor(Math.abs(Math.sin(i + 1)) * T32));
var MD5_S2 = [];
for (const four of [[7, 12, 17, 22], [5, 9, 14, 20], [4, 11, 16, 23], [6, 10, 15, 21]]) for (let k = 0; k < 4; k++) MD5_S2.push(...four);
var CRC_TABLE2 = Array.from({ length: 256 }, (_, n) => {
  let c = n;
  for (let k = 0; k < 8; k++) c = c & 1 ? 3988292384 ^ c >>> 1 : c >>> 1;
  return c >>> 0;
});
var POW2_32 = Array.from({ length: 33 }, (_, k) => String(2 ** k));
var ABC = [..."abcdefghijklmnopqrstuvwxyz"];
var strs = (xs) => xs.map(String);
var v = varReporter;
var listField = (l) => ({ LIST: { value: l.name, id: l.id } });
var clearList = (l) => block("data_deletealloflist", {}, listField(l));
var pushList = (l, x) => block("data_addtolist", { ITEM: valueInput(x) }, listField(l));
var lenList = (l) => block("data_lengthoflist", {}, listField(l));
var replaceItem = (l, i, x) => block("data_replaceitemoflist", { INDEX: valueInput(i, 7), ITEM: valueInput(x) }, listField(l));
function words(c) {
  const L = (n) => () => v(c.local(n));
  const nib = (a, b, op, n = 8) => callR(c.helper("nib"), [a, b, op, n]);
  return {
    L,
    xor: (a, b) => nib(a, b, 2),
    and: (a, b) => nib(a, b, 0),
    or: (a, b) => nib(a, b, 1),
    nib,
    m32: (x) => mod(x, T32),
    /** x turned right by n bits (n a fixed number from 1 to 31; x a variable: it's read twice) */
    rotr: (x, n) => add(mathop("floor", div(x(), 2 ** n)), mul(mod(x(), 2 ** n), 2 ** (32 - n))),
    rotl: (x, n) => add(mathop("floor", div(x(), 2 ** (32 - n))), mul(mod(x(), 2 ** (32 - n)), 2 ** n)),
    shr: (x, n) => mathop("floor", div(x(), 2 ** n)),
    set: (n, x) => setVariable(c.local(n), x),
    sum: (...xs) => xs.reduce((a, b) => add(a, b))
  };
}
var wordBE = (bytes, p) => add(
  add(mul(itemOf(bytes, p()), 16777216), mul(itemOf(bytes, add(p(), 1)), 65536)),
  add(mul(itemOf(bytes, add(p(), 2)), 256), itemOf(bytes, add(p(), 3)))
);
var wordLE = (bytes, p) => add(
  add(itemOf(bytes, p()), mul(itemOf(bytes, add(p(), 1)), 256)),
  add(mul(itemOf(bytes, add(p(), 2)), 65536), mul(itemOf(bytes, add(p(), 3)), 16777216))
);
var CRYPTO_HELPERS = {
  nib: {
    // a and / or / xor b (op 0, 1, 2), over n hex digits (whole numbers from 0)
    args: ["a", "b", "op", "n"],
    locals: ["x", "y", "r", "p", "u", "w"],
    lists: { nibops: NIB_OPS },
    body: (c) => {
      const x = v(c.local("x"));
      return [
        setVariable(c.local("x"), c.arg("a")),
        setVariable(c.local("y"), c.arg("b")),
        setVariable(c.local("r"), 0),
        setVariable(c.local("p"), 1),
        repeat(c.arg("n"), [
          setVariable(c.local("u"), mod(x, 16)),
          setVariable(c.local("w"), mod(v(c.local("y")), 16)),
          changeVariable(c.local("r"), mul(itemOf(c.list("nibops"), add(add(mul(c.arg("op"), 256), mul(v(c.local("u")), 16)), add(v(c.local("w")), 1))), v(c.local("p")))),
          setVariable(c.local("x"), div(sub(v(c.local("x")), v(c.local("u"))), 16)),
          setVariable(c.local("y"), div(sub(v(c.local("y")), v(c.local("w"))), 16)),
          setVariable(c.local("p"), mul(v(c.local("p")), 16))
        ]),
        ret(v(c.local("r")))
      ];
    }
  },
  hexword: {
    // a 32-bit word as 8 hex digits (big-endian)
    args: ["w"],
    body: (c) => {
      const byte = (k) => callR(c.helper("hexbyte"), [mod(mathop("floor", div(c.arg("w"), 2 ** k)), 256)]);
      return [ret(join(join(byte(24), byte(16)), join(byte(8), byte(0))))];
    }
  },
  hexwordle: {
    // the same, little-endian (MD5)
    args: ["w"],
    body: (c) => {
      const byte = (k) => callR(c.helper("hexbyte"), [mod(mathop("floor", div(c.arg("w"), 2 ** k)), 256)]);
      return [ret(join(join(byte(0), byte(8)), join(byte(16), byte(24))))];
    }
  },
  mdpad: {
    // pads the bytes list for SHA / MD5: 128, zeros up to 56 (mod 64), then the length in bits (8 bytes; le 1: little-endian)
    args: ["n", "le"],
    locals: ["hi", "lo"],
    lists: { bytes: [] },
    body: (c) => {
      const bytes = c.list("bytes");
      const put = (w, order) => order.map((k) => pushList(bytes, mod(mathop("floor", div(w(), 2 ** k)), 256)));
      const hi = () => v(c.local("hi")), lo = () => v(c.local("lo"));
      return [
        pushList(bytes, 128),
        repeatUntil(eq(mod(lenList(bytes), 64), 56), [pushList(bytes, 0)]),
        setVariable(c.local("hi"), mathop("floor", div(mul(c.arg("n"), 8), T32))),
        setVariable(c.local("lo"), mod(mul(c.arg("n"), 8), T32)),
        ifElse(eq(c.arg("le"), 1), [...put(lo, [0, 8, 16, 24]), ...put(hi, [0, 8, 16, 24])], [...put(hi, [24, 16, 8, 0]), ...put(lo, [24, 16, 8, 0])]),
        ret("")
      ];
    }
  },
  sha256: {
    args: ["text"],
    locals: ["n", "i", "j", "a", "b", "c", "d", "e", "f", "g", "h", "t1", "t2", "s0", "s1", "w", "x"],
    lists: { bytes: [], shaw: [], shah: [], sha256k: strs(SHA256_K) },
    body: (c) => {
      const W = words(c);
      const { L, xor, and: and2, or: or2, m32, rotr: rotr4, shr, set } = W;
      const bytes = c.list("bytes"), w = c.list("shaw"), H = c.list("shah"), K = c.list("sha256k");
      const vars = ["a", "b", "c", "d", "e", "f", "g", "h"];
      return [
        set("n", callR(c.helper("bytesof"), [c.arg("text")])),
        set("x", callR(c.helper("mdpad"), [L("n")(), 0])),
        clearList(H),
        ...SHA256_H.map((h) => pushList(H, h)),
        set("i", 1),
        repeatUntil(gt(L("i")(), lenList(bytes)), [
          clearList(w),
          set("j", 0),
          repeat(16, [pushList(w, wordBE(bytes, () => add(L("i")(), mul(L("j")(), 4)))), changeVariable(c.local("j"), 1)]),
          // (j: the next word's number from 0; W[j - k] is item j - k + 1)
          repeat(48, [
            set("w", itemOf(w, sub(L("j")(), 14))),
            set("s0", xor(xor(rotr4(L("w"), 7), rotr4(L("w"), 18)), shr(L("w"), 3))),
            set("w", itemOf(w, sub(L("j")(), 1))),
            set("s1", xor(xor(rotr4(L("w"), 17), rotr4(L("w"), 19)), shr(L("w"), 10))),
            pushList(w, m32(W.sum(itemOf(w, sub(L("j")(), 15)), L("s0")(), itemOf(w, sub(L("j")(), 6)), L("s1")()))),
            changeVariable(c.local("j"), 1)
          ]),
          ...vars.map((n, k) => set(n, itemOf(H, k + 1))),
          set("j", 1),
          repeat(64, [
            set("s1", xor(xor(rotr4(L("e"), 6), rotr4(L("e"), 11)), rotr4(L("e"), 25))),
            set("t1", m32(W.sum(L("h")(), L("s1")(), xor(L("g")(), and2(L("e")(), xor(L("f")(), L("g")()))), itemOf(K, L("j")()), itemOf(w, L("j")())))),
            set("s0", xor(xor(rotr4(L("a"), 2), rotr4(L("a"), 13)), rotr4(L("a"), 22))),
            set("t2", m32(add(L("s0")(), or2(and2(L("a")(), L("b")()), and2(L("c")(), or2(L("a")(), L("b")())))))),
            set("h", L("g")()),
            set("g", L("f")()),
            set("f", L("e")()),
            set("e", m32(add(L("d")(), L("t1")()))),
            set("d", L("c")()),
            set("c", L("b")()),
            set("b", L("a")()),
            set("a", m32(add(L("t1")(), L("t2")()))),
            changeVariable(c.local("j"), 1)
          ]),
          ...vars.map((n, k) => replaceItem(H, k + 1, m32(add(itemOf(H, k + 1), L(n)())))),
          changeVariable(c.local("i"), 64)
        ]),
        ret(vars.map((_, k) => callR(c.helper("hexword"), [itemOf(H, k + 1)])).reduce((a, b) => join(a, b)))
      ];
    }
  },
  sha1: {
    args: ["text"],
    locals: ["n", "i", "j", "a", "b", "c", "d", "e", "f", "k", "t", "w", "x"],
    lists: { bytes: [], shaw: [], shah: [] },
    body: (c) => {
      const W = words(c);
      const { L, xor, and: and2, or: or2, m32, rotl: rotl4, set } = W;
      const bytes = c.list("bytes"), w = c.list("shaw"), H = c.list("shah");
      const vars = ["a", "b", "c", "d", "e"];
      return [
        set("n", callR(c.helper("bytesof"), [c.arg("text")])),
        set("x", callR(c.helper("mdpad"), [L("n")(), 0])),
        clearList(H),
        ...SHA1_H.map((h) => pushList(H, h)),
        set("i", 1),
        repeatUntil(gt(L("i")(), lenList(bytes)), [
          clearList(w),
          set("j", 0),
          repeat(16, [pushList(w, wordBE(bytes, () => add(L("i")(), mul(L("j")(), 4)))), changeVariable(c.local("j"), 1)]),
          repeat(64, [
            set("w", xor(xor(itemOf(w, sub(L("j")(), 2)), itemOf(w, sub(L("j")(), 7))), xor(itemOf(w, sub(L("j")(), 13)), itemOf(w, sub(L("j")(), 15))))),
            pushList(w, rotl4(L("w"), 1)),
            changeVariable(c.local("j"), 1)
          ]),
          ...vars.map((n, k) => set(n, itemOf(H, k + 1))),
          set("j", 1),
          repeat(80, [
            ifElse(not(gt(L("j")(), 20)), [set("f", xor(L("d")(), and2(L("b")(), xor(L("c")(), L("d")())))), set("k", 1518500249)], [
              ifElse(not(gt(L("j")(), 40)), [set("f", xor(xor(L("b")(), L("c")()), L("d")())), set("k", 1859775393)], [
                ifElse(not(gt(L("j")(), 60)), [set("f", or2(and2(L("b")(), L("c")()), and2(L("d")(), or2(L("b")(), L("c")())))), set("k", 2400959708)], [
                  set("f", xor(xor(L("b")(), L("c")()), L("d")())),
                  set("k", 3395469782)
                ])
              ])
            ]),
            set("t", m32(W.sum(rotl4(L("a"), 5), L("f")(), L("e")(), L("k")(), itemOf(w, L("j")())))),
            set("e", L("d")()),
            set("d", L("c")()),
            set("c", rotl4(L("b"), 30)),
            set("b", L("a")()),
            set("a", L("t")()),
            changeVariable(c.local("j"), 1)
          ]),
          ...vars.map((n, k) => replaceItem(H, k + 1, m32(add(itemOf(H, k + 1), L(n)())))),
          changeVariable(c.local("i"), 64)
        ]),
        ret(vars.map((_, k) => callR(c.helper("hexword"), [itemOf(H, k + 1)])).reduce((a, b) => join(a, b)))
      ];
    }
  },
  md5: {
    args: ["text"],
    locals: ["n", "i", "j", "a", "b", "c", "d", "f", "g", "s", "x", "aa", "bb", "cc", "dd"],
    lists: { bytes: [], shaw: [], md5k: strs(MD5_K2), md5s: strs(MD5_S2), pow2x: POW2_32 },
    body: (c) => {
      const W = words(c);
      const { L, xor, and: and2, or: or2, m32, set } = W;
      const bytes = c.list("bytes"), M2 = c.list("shaw"), K = c.list("md5k"), S = c.list("md5s"), P2 = c.list("pow2x");
      const vars = ["a", "b", "c", "d"];
      const hiPart = () => itemOf(P2, sub(33, L("s")()));
      const rotlF = add(mul(mod(L("f")(), hiPart()), itemOf(P2, add(L("s")(), 1))), mathop("floor", div(L("f")(), hiPart())));
      return [
        set("n", callR(c.helper("bytesof"), [c.arg("text")])),
        set("x", callR(c.helper("mdpad"), [L("n")(), 1])),
        set("aa", 1732584193),
        set("bb", 4023233417),
        set("cc", 2562383102),
        set("dd", 271733878),
        set("i", 1),
        repeatUntil(gt(L("i")(), lenList(bytes)), [
          clearList(M2),
          set("j", 0),
          repeat(16, [pushList(M2, wordLE(bytes, () => add(L("i")(), mul(L("j")(), 4)))), changeVariable(c.local("j"), 1)]),
          set("a", L("aa")()),
          set("b", L("bb")()),
          set("c", L("cc")()),
          set("d", L("dd")()),
          set("j", 0),
          repeat(64, [
            ifElse(lt(L("j")(), 16), [set("f", xor(L("d")(), and2(L("b")(), xor(L("c")(), L("d")())))), set("g", L("j")())], [
              ifElse(lt(L("j")(), 32), [set("f", xor(L("c")(), and2(L("d")(), xor(L("b")(), L("c")())))), set("g", mod(add(mul(5, L("j")()), 1), 16))], [
                ifElse(lt(L("j")(), 48), [set("f", xor(xor(L("b")(), L("c")()), L("d")())), set("g", mod(add(mul(3, L("j")()), 5), 16))], [
                  set("f", xor(L("c")(), or2(L("b")(), sub(ONES, L("d")())))),
                  set("g", mod(mul(7, L("j")()), 16))
                ])
              ])
            ]),
            set("f", m32(W.sum(L("f")(), L("a")(), itemOf(K, add(L("j")(), 1)), itemOf(M2, add(L("g")(), 1))))),
            set("s", itemOf(S, add(L("j")(), 1))),
            set("a", L("d")()),
            set("d", L("c")()),
            set("c", L("b")()),
            set("b", m32(add(L("b")(), rotlF))),
            changeVariable(c.local("j"), 1)
          ]),
          set("aa", m32(add(L("aa")(), L("a")()))),
          set("bb", m32(add(L("bb")(), L("b")()))),
          set("cc", m32(add(L("cc")(), L("c")()))),
          set("dd", m32(add(L("dd")(), L("d")()))),
          changeVariable(c.local("i"), 64)
        ]),
        ret(vars.map((n) => callR(c.helper("hexwordle"), [L(n + n)()])).reduce((a, b) => join(a, b)))
      ];
    }
  },
  crc32: {
    args: ["text"],
    locals: ["n", "i", "r"],
    lists: { bytes: [], crctable: strs(CRC_TABLE2) },
    body: (c) => {
      const { L, nib, set } = words(c);
      return [
        set("n", callR(c.helper("bytesof"), [c.arg("text")])),
        set("r", ONES),
        set("i", 0),
        repeat(L("n")(), [
          changeVariable(c.local("i"), 1),
          set("r", nib(mathop("floor", div(L("r")(), 256)), itemOf(c.list("crctable"), add(nib(mod(L("r")(), 256), itemOf(c.list("bytes"), L("i")()), 2, 2), 1)), 2))
        ]),
        ret(callR(c.helper("hexword"), [sub(ONES, L("r")())]))
      ];
    }
  },
  fnv1a: {
    // FNV-1a, 32 bits: h = (h xor byte) × 16777619, kept to 32 bits (16777619 = 2^24 + 403, so nothing gets too big)
    args: ["text"],
    locals: ["n", "i", "h"],
    lists: { bytes: [] },
    body: (c) => {
      const { L, nib, set, m32 } = words(c);
      return [
        set("n", callR(c.helper("bytesof"), [c.arg("text")])),
        set("h", 2166136261),
        set("i", 0),
        repeat(L("n")(), [
          changeVariable(c.local("i"), 1),
          set("h", add(sub(L("h")(), mod(L("h")(), 256)), nib(mod(L("h")(), 256), itemOf(c.list("bytes"), L("i")()), 2, 2))),
          set("h", m32(add(mul(L("h")(), 403), mul(mod(L("h")(), 256), 16777216))))
        ]),
        ret(callR(c.helper("hexword"), [L("h")()]))
      ];
    }
  },
  // ---- ciphers (plain Scratch: letters come out small)
  caesar: {
    args: ["text", "n"],
    locals: ["r", "i", "ch", "k", "q"],
    lists: { abc26: ABC },
    body: (c) => {
      const { L, set } = words(c);
      const abc = c.list("abc26");
      return [
        set("k", mod(round(c.arg("n")), 26)),
        set("r", ""),
        set("i", 0),
        repeat(lengthOf(c.arg("text")), [
          changeVariable(c.local("i"), 1),
          set("ch", letterOf(L("i")(), c.arg("text"))),
          set("q", itemNumOf(abc, L("ch")())),
          ifElse(gt(L("q")(), 0), [set("r", join(L("r")(), itemOf(abc, add(mod(add(sub(L("q")(), 1), L("k")()), 26), 1))))], [set("r", join(L("r")(), L("ch")()))])
        ]),
        ret(L("r")())
      ];
    }
  },
  vigenere: {
    // dir 1: encode, -1: decode. The key's letters (others in it are skipped); letters in the text move, the rest stay
    args: ["text", "key", "dir"],
    locals: ["r", "i", "j", "ch", "q", "kn"],
    lists: { abc26: ABC, vkeys: [] },
    body: (c) => {
      const { L, set } = words(c);
      const abc = c.list("abc26"), keys = c.list("vkeys");
      return [
        clearList(keys),
        set("i", 0),
        repeat(lengthOf(c.arg("key")), [
          changeVariable(c.local("i"), 1),
          set("q", itemNumOf(abc, letterOf(L("i")(), c.arg("key")))),
          ifThen(gt(L("q")(), 0), [pushList(keys, sub(L("q")(), 1))])
        ]),
        set("kn", lenList(keys)),
        ifThen(eq(L("kn")(), 0), [ret(c.arg("text"))]),
        set("r", ""),
        set("i", 0),
        set("j", 0),
        repeat(lengthOf(c.arg("text")), [
          changeVariable(c.local("i"), 1),
          set("ch", letterOf(L("i")(), c.arg("text"))),
          set("q", itemNumOf(abc, L("ch")())),
          ifElse(gt(L("q")(), 0), [
            set("r", join(L("r")(), itemOf(abc, add(mod(add(sub(L("q")(), 1), mul(c.arg("dir"), itemOf(keys, add(mod(L("j")(), L("kn")()), 1)))), 26), 1)))),
            changeVariable(c.local("j"), 1)
          ], [set("r", join(L("r")(), L("ch")()))])
        ]),
        ret(L("r")())
      ];
    }
  },
  xorkey: {
    // the key's UTF-8 bytes into the xkey list; gives how many
    args: ["key"],
    locals: ["n", "i"],
    lists: { bytes: [], xkey: [] },
    body: (c) => {
      const { L, set } = words(c);
      return [
        set("n", callR(c.helper("bytesof"), [c.arg("key")])),
        clearList(c.list("xkey")),
        set("i", 0),
        repeat(L("n")(), [changeVariable(c.local("i"), 1), pushList(c.list("xkey"), itemOf(c.list("bytes"), L("i")()))]),
        ret(L("n")())
      ];
    }
  },
  xorhex: {
    // each byte of the text xor the key's bytes (round and round), as hex
    args: ["text", "key"],
    locals: ["kn", "n", "i", "b", "r"],
    lists: { bytes: [], xkey: [] },
    body: (c) => {
      const { L, nib, set } = words(c);
      return [
        set("kn", callR(c.helper("xorkey"), [c.arg("key")])),
        set("n", callR(c.helper("bytesof"), [c.arg("text")])),
        set("r", ""),
        set("i", 0),
        repeat(L("n")(), [
          changeVariable(c.local("i"), 1),
          set("b", itemOf(c.list("bytes"), L("i")())),
          ifThen(gt(L("kn")(), 0), [set("b", nib(L("b")(), itemOf(c.list("xkey"), add(mod(sub(L("i")(), 1), L("kn")()), 1)), 2, 2))]),
          set("r", join(L("r")(), callR(c.helper("hexbyte"), [L("b")()])))
        ]),
        ret(L("r")())
      ];
    }
  },
  unxorhex: {
    // back: hex pairs, xor the key's bytes, as UTF-8 text
    args: ["text", "key"],
    locals: ["kn", "i", "j", "h", "l", "b"],
    lists: { bytes: [], xkey: [] },
    body: (c) => {
      const { L, nib, set } = words(c);
      return [
        set("kn", callR(c.helper("xorkey"), [c.arg("key")])),
        clearList(c.list("bytes")),
        set("i", 1),
        set("j", 0),
        repeatUntil(gt(L("i")(), lengthOf(c.arg("text"))), [
          set("h", callR(c.helper("hexval"), [letterOf(L("i")(), c.arg("text"))])),
          set("l", callR(c.helper("hexval"), [letterOf(add(L("i")(), 1), c.arg("text"))])),
          ifThen(not(gt(0, L("h")())), [ifThen(not(gt(0, L("l")())), [
            set("b", add(mul(L("h")(), 16), L("l")())),
            ifThen(gt(L("kn")(), 0), [set("b", nib(L("b")(), itemOf(c.list("xkey"), add(mod(L("j")(), L("kn")()), 1)), 2, 2))]),
            pushList(c.list("bytes"), L("b")()),
            changeVariable(c.local("j"), 1)
          ])]),
          changeVariable(c.local("i"), 2)
        ]),
        ret(callR(c.helper("bytestext"), []))
      ];
    }
  }
};

// src/compiler/passes/crypto-aes.ts
var AES = { ENCRYPT: "sb_crypto_encrypt", DECRYPT: "sb_crypto_decrypt" };
var AES_INPUTS = { [AES.ENCRYPT]: ["A", "B"], [AES.DECRYPT]: ["A", "B"] };
var AES_PREFIX = "aes1:";
var AES_ITERATIONS = 100;
var AES_SALT = 16;
var AES_IV = 12;
var AES_TAG = 16;
var SBOX = [];
{
  let p = 1, q = 1;
  const rotl8 = (x, s) => (x << s | x >>> 8 - s) & 255;
  do {
    p = (p ^ p << 1 & 255 ^ (p & 128 ? 27 : 0)) & 255;
    q ^= q << 1;
    q ^= q << 2;
    q ^= q << 4;
    q &= 255;
    if (q & 128) q ^= 9;
    SBOX[p] = q ^ rotl8(q, 1) ^ rotl8(q, 2) ^ rotl8(q, 3) ^ rotl8(q, 4) ^ 99;
  } while (p !== 1);
  SBOX[0] = 99;
}
var XT2 = SBOX.map((_, a) => (a << 1 ^ (a & 128 ? 27 : 0)) & 255);
var XT3 = XT2.map((x, a) => x ^ a);
var RCON = [1, 2, 4, 8, 16, 32, 64];
var GHR = [0, 7200, 14400, 9312, 28800, 27808, 18624, 21728, 57600, 64800, 55616, 50528, 37248, 36256, 43456, 46560].flatMap((r) => [r >> 8, r & 255]);
var XOR4 = Array.from({ length: 256 }, (_, i) => i >> 4 ^ i & 15);
var HEX = "0123456789abcdef";
var strs2 = (xs) => xs.map(String);
var LISTS = {
  x8: [],
  xor4: strs2(XOR4),
  sbox: strs2(SBOX),
  xt2: strs2(XT2),
  xt3: strs2(XT3),
  rcon: strs2(RCON),
  ghr: strs2(GHR),
  hex16: [...HEX],
  sha256k: strs2(SHA256_K),
  s2h: [],
  s2b: [],
  s2w: [],
  s2m: [],
  s2d: [],
  s2i: [],
  s2o: [],
  pw: [],
  salt: [],
  aeskey: [],
  aesrk: [],
  aess: [],
  aest: [],
  ghm: [],
  ghy: [],
  ghz: [],
  gcmiv: [],
  gcmp: [],
  gcmc: [],
  gcmt: [],
  gcmt2: [],
  gcmin: [],
  bytes: []
};
var v2 = varReporter;
var listField2 = (l) => ({ LIST: { value: l.name, id: l.id } });
var floor = (x) => mathop("floor", x);
var random = (from, to) => block("operator_random", { FROM: numInput(from), TO: numInput(to) });
function kit(c) {
  const list = c.list;
  const L = (n) => v2(c.local(n));
  const set = (n, x) => setVariable(c.local(n), x);
  const inc = (n, by = 1) => changeVariable(c.local(n), by);
  const at = (l, i) => itemOf(list(l), i);
  const put = (l, i, x) => block("data_replaceitemoflist", { INDEX: valueInput(i, 7), ITEM: valueInput(x) }, listField2(list(l)));
  const push = (l, x) => block("data_addtolist", { ITEM: valueInput(x) }, listField2(list(l)));
  const clear = (l) => block("data_deletealloflist", {}, listField2(list(l)));
  const len = (l) => block("data_lengthoflist", {}, listField2(list(l)));
  const x8 = (a, b) => at("x8", add(add(mul(a, 256), b), 1));
  const run = (name, args = []) => set("_", callR(c.helper(name), args));
  const copy = (src, dst, opts = {}) => {
    const i = opts.i ?? "ci";
    return [
      ...opts.clear === false ? [] : [clear(dst)],
      set(i, opts.from ?? 1),
      repeat(opts.count ?? len(src), [push(dst, at(src, L(i))), inc(i)])
    ];
  };
  const zeros = (l, n) => [clear(l), repeat(n, [push(l, 0)])];
  const hexOut = (l) => [
    set("hi", 1),
    repeat(len(l), [
      set("hb", at(l, L("hi"))),
      set("r", join(L("r"), join(letterOf(add(floor(div(L("hb"), 16)), 1), HEX), letterOf(add(mod(L("hb"), 16), 1), HEX)))),
      inc("hi")
    ])
  ];
  const hexIn = (t, from, count, l) => [
    clear(l),
    set("hi", from),
    repeat(count, [
      set("hh", itemNumOf(list("hex16"), letterOf(L("hi"), t()))),
      set("hl", itemNumOf(list("hex16"), letterOf(add(L("hi"), 1), t()))),
      ifThen(or(eq(L("hh"), 0), eq(L("hl"), 0)), [set("bad", 1)]),
      push(l, add(mul(sub(L("hh"), 1), 16), sub(L("hl"), 1))),
      inc("hi", 2)
    ])
  ];
  return { L, set, inc, at, put, push, clear, len, x8, run, copy, zeros, hexOut, hexIn };
}
function byteOf(L, n, k) {
  if (k === 0) return mod(L(n), 256);
  if (k === 3) return floor(div(L(n), 16777216));
  return mod(floor(div(L(n), 2 ** (8 * k))), 256);
}
var T322 = 4294967296;
var ONES2 = T322 - 1;
var def = (args, body) => ({ args, lists: LISTS, body });
var AES_HELPERS = {
  aesinit: def([], (c) => {
    const { L, set, inc, at, push, clear, len } = kit(c);
    return [
      ifThen(not(eq(len("x8"), 65536)), [
        clear("x8"),
        set("a", 0),
        repeat(16, [
          set("b", 0),
          repeat(16, [
            set("c", 0),
            repeat(16, [
              set("h", mul(at("xor4", add(add(mul(L("a"), 16), L("c")), 1)), 16)),
              set("d", add(mul(L("b"), 16), 1)),
              set("e", 0),
              repeat(16, [push("x8", add(L("h"), at("xor4", add(L("d"), L("e"))))), inc("e")]),
              inc("c")
            ]),
            inc("b")
          ]),
          inc("a")
        ])
      ]),
      ret("")
    ];
  }),
  // ---- SHA-256 on words (state s2h, 8 words), for HMAC / PBKDF2
  s2c: def(["p"], (c) => {
    const { L, set, inc, at, push, clear, x8 } = kit(c);
    const xw = (a, b) => [0, 1, 2, 3].map((k) => {
      const x = x8(byteOf(L, a, k), byteOf(L, b, k));
      return k === 0 ? x : mul(x, 2 ** (8 * k));
    }).reduce((p, q) => add(p, q));
    const rotr4 = (n, s) => add(floor(div(L(n), 2 ** s)), mul(mod(L(n), 2 ** s), 2 ** (32 - s)));
    const shr = (n, s) => floor(div(L(n), 2 ** s));
    const m32 = (x) => mod(x, T322);
    const sum = (...xs) => xs.reduce((p, q) => add(p, q));
    const sigma = (out2, n, r1, r2, r3, shift3 = false) => [
      set("u", rotr4(n, r1)),
      set("t", rotr4(n, r2)),
      set("u", xw("u", "t")),
      set("t", shift3 ? shr(n, r3) : rotr4(n, r3)),
      set(out2, xw("u", "t"))
    ];
    const vars = ["a", "b", "c", "d", "e", "f", "g", "h"];
    const wordAt = (i) => add(
      add(mul(at("s2b", i()), 16777216), mul(at("s2b", add(i(), 1)), 65536)),
      add(mul(at("s2b", add(i(), 2)), 256), at("s2b", add(i(), 3)))
    );
    return [
      clear("s2w"),
      set("i", c.arg("p")),
      repeat(16, [push("s2w", wordAt(() => L("i"))), inc("i", 4)]),
      set("j", 17),
      repeat(48, [
        set("w", at("s2w", sub(L("j"), 15))),
        ...sigma("s0", "w", 7, 18, 3, true),
        set("w", at("s2w", sub(L("j"), 2))),
        ...sigma("s1", "w", 17, 19, 10, true),
        push("s2w", m32(sum(at("s2w", sub(L("j"), 16)), L("s0"), at("s2w", sub(L("j"), 7)), L("s1")))),
        inc("j")
      ]),
      ...vars.map((n, k) => set(n, at("s2h", k + 1))),
      set("j", 1),
      repeat(64, [
        ...sigma("s1", "e", 6, 11, 25),
        // ch = (e and f) + ((not e) and g): those bits never overlap
        set("u", xw("e", "f")),
        set("ch", div(sub(add(L("e"), L("f")), L("u")), 2)),
        set("n", sub(ONES2, L("e"))),
        set("t", xw("n", "g")),
        set("ch", add(L("ch"), div(sub(add(L("n"), L("g")), L("t")), 2))),
        set("t1", m32(sum(L("h"), L("s1"), L("ch"), at("sha256k", L("j")), at("s2w", L("j"))))),
        ...sigma("s0", "a", 2, 13, 22),
        // maj = (a and b) + (c and (a xor b))
        set("x", xw("a", "b")),
        set("m", div(sub(add(L("a"), L("b")), L("x")), 2)),
        set("t", xw("c", "x")),
        set("m", add(L("m"), div(sub(add(L("c"), L("x")), L("t")), 2))),
        set("t2", m32(add(L("s0"), L("m")))),
        set("h", L("g")),
        set("g", L("f")),
        set("f", L("e")),
        set("e", m32(add(L("d"), L("t1")))),
        set("d", L("c")),
        set("c", L("b")),
        set("b", L("a")),
        set("a", m32(add(L("t1"), L("t2")))),
        inc("j")
      ]),
      ...vars.map((n, k) => block("data_replaceitemoflist", { INDEX: valueInput(k + 1, 7), ITEM: valueInput(m32(add(at("s2h", k + 1), L(n)))) }, listField2(c.list("s2h")))),
      ret("")
    ];
  }),
  s2out: def([], (c) => {
    const { L, set, inc, at, push, clear } = kit(c);
    return [
      clear("s2d"),
      set("k", 1),
      repeat(8, [
        set("w", at("s2h", L("k"))),
        push("s2d", floor(div(L("w"), 16777216))),
        push("s2d", mod(floor(div(L("w"), 65536)), 256)),
        push("s2d", mod(floor(div(L("w"), 256)), 256)),
        push("s2d", mod(L("w"), 256)),
        inc("k")
      ]),
      ret("")
    ];
  }),
  s2all: def([], (c) => {
    const { L, set, inc, push, clear, len, run, copy } = kit(c);
    return [
      ...copy("s2m", "s2b"),
      set("n", len("s2m")),
      push("s2b", 128),
      repeatUntil(eq(mod(len("s2b"), 64), 56), [push("s2b", 0)]),
      set("hi", floor(div(mul(L("n"), 8), T322))),
      set("lo", mod(mul(L("n"), 8), T322)),
      ...["hi", "lo"].flatMap((n) => [24, 16, 8, 0].map((k) => push("s2b", mod(floor(div(L(n), 2 ** k)), 256)))),
      clear("s2h"),
      ...SHA256_H.map((h) => push("s2h", h)),
      set("p", 1),
      repeatUntil(gt(L("p"), len("s2b")), [run("s2c", [L("p")]), inc("p", 64)]),
      run("s2out"),
      ret("")
    ];
  }),
  hmkey: def([], (c) => {
    const { L, set, inc, at, push, clear, len, x8, run, copy } = kit(c);
    const state = (pad3, out2) => [
      clear("s2b"),
      set("i", 1),
      repeat(64, [ifElse(gt(L("i"), len("pw")), [push("s2b", pad3)], [push("s2b", x8(at("pw", L("i")), pad3))]), inc("i")]),
      clear("s2h"),
      ...SHA256_H.map((h) => push("s2h", h)),
      run("s2c", [1]),
      ...copy("s2h", out2)
    ];
    return [
      ifThen(gt(len("pw"), 64), [...copy("pw", "s2m"), run("s2all"), ...copy("s2d", "pw")]),
      ...state(54, "s2i"),
      ...state(92, "s2o"),
      ret("")
    ];
  }),
  hmsg: def(["n"], (c) => {
    const { L, set, push, clear, run, copy } = kit(c);
    return [
      ...copy("s2i", "s2h"),
      ...copy("s2m", "s2b", { count: c.arg("n") }),
      push("s2b", 128),
      repeat(sub(55, c.arg("n")), [push("s2b", 0)]),
      set("bits", mul(add(64, c.arg("n")), 8)),
      repeat(6, [push("s2b", 0)]),
      push("s2b", floor(div(L("bits"), 256))),
      push("s2b", mod(L("bits"), 256)),
      run("s2c", [1]),
      run("s2out"),
      ...copy("s2o", "s2h"),
      ...copy("s2d", "s2b"),
      push("s2b", 128),
      repeat(29, [push("s2b", 0)]),
      push("s2b", 3),
      push("s2b", 0),
      // ((64 + 32) × 8 = 768 bits)
      run("s2c", [1]),
      run("s2out"),
      ret("")
    ];
  }),
  pbkdf2: def([], (c) => {
    const { L, set, inc, at, put, push, x8, run, copy } = kit(c);
    return [
      run("hmkey"),
      ...copy("salt", "s2m"),
      push("s2m", 0),
      push("s2m", 0),
      push("s2m", 0),
      push("s2m", 1),
      run("hmsg", [AES_SALT + 4]),
      ...copy("s2d", "aeskey"),
      repeat(AES_ITERATIONS - 1, [
        ...copy("s2d", "s2m"),
        run("hmsg", [32]),
        set("k", 1),
        repeat(32, [put("aeskey", L("k"), x8(at("aeskey", L("k")), at("s2d", L("k")))), inc("k")])
      ]),
      ret("")
    ];
  }),
  // ---- AES-256
  aesexp: def([], (c) => {
    const { L, set, inc, at, push, x8, copy } = kit(c);
    const S = (x) => at("sbox", add(x, 1));
    const t = (k) => L(`t${k}`);
    return [
      ...copy("aeskey", "aesrk"),
      set("i", 8),
      repeat(52, [
        set("p", sub(mul(L("i"), 4), 3)),
        ...[0, 1, 2, 3].map((k) => set(`t${k}`, at("aesrk", add(L("p"), k)))),
        ifElse(eq(mod(L("i"), 8), 0), [
          set("u0", x8(S(t(1)), at("rcon", div(L("i"), 8)))),
          set("u1", S(t(2))),
          set("u2", S(t(3))),
          set("u3", S(t(0)))
        ], [
          ifElse(eq(mod(L("i"), 8), 4), [0, 1, 2, 3].map((k) => set(`u${k}`, S(t(k)))), [0, 1, 2, 3].map((k) => set(`u${k}`, t(k))))
        ]),
        ...[0, 1, 2, 3].map((k) => push("aesrk", x8(at("aesrk", add(L("p"), k - 28)), L(`u${k}`)))),
        inc("i")
      ]),
      ret("")
    ];
  }),
  aesenc: def([], (c) => {
    const { L, set, inc, at, put, x8, zeros, len } = kit(c);
    const S = (x) => at("sbox", add(x, 1));
    const ks = [...Array(16).keys()];
    const shifted = (k) => {
      const row = k % 4, col = (k - row) / 4;
      return row + 4 * ((col + row) % 4);
    };
    const subShift = () => ks.map((k) => put("aest", k + 1, S(at("aess", shifted(k) + 1))));
    const a = (col, j) => at("aest", 4 * col + j % 4 + 1);
    const mix = ks.map((k) => {
      const i = k % 4, col = (k - i) / 4;
      const sum = x8(x8(x8(at("xt2", add(a(col, i), 1)), at("xt3", add(a(col, i + 1), 1))), a(col, i + 2)), a(col, i + 3));
      return put("aess", k + 1, x8(sum, at("aesrk", add(L("r"), k + 1))));
    });
    return [
      ifThen(not(eq(len("aest"), 16)), zeros("aest", 16)),
      ...ks.map((k) => put("aess", k + 1, x8(at("aess", k + 1), at("aesrk", k + 1)))),
      set("r", 16),
      repeat(13, [...subShift(), ...mix, inc("r", 16)]),
      ...subShift(),
      ...ks.map((k) => put("aess", k + 1, x8(at("aest", k + 1), at("aesrk", 224 + k + 1)))),
      ret("")
    ];
  }),
  // ---- GCM
  ghinit: def([], (c) => {
    const { L, set, inc, at, put, x8, run, zeros } = kit(c);
    const halve = (i) => {
      const s = 2 * i * 16, d = i * 16;
      return [
        set("lsb", mod(at("ghm", s + 16), 2)),
        ...[15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1].map((k) => put("ghm", d + k + 1, add(floor(div(at("ghm", s + k + 1), 2)), mul(mod(at("ghm", s + k), 2), 128)))),
        put("ghm", d + 1, floor(div(at("ghm", s + 1), 2))),
        ifThen(eq(L("lsb"), 1), [put("ghm", d + 1, x8(at("ghm", d + 1), 225))])
      ];
    };
    const sums = (i) => [
      set("j", 1),
      repeat(i - 1, [
        set("k", 1),
        repeat(16, [put("ghm", add(mul(add(L("j"), i), 16), L("k")), x8(at("ghm", add(i * 16, L("k"))), at("ghm", add(mul(L("j"), 16), L("k"))))), inc("k")]),
        inc("j")
      ])
    ];
    return [
      ...zeros("aess", 16),
      run("aesenc"),
      ...zeros("ghm", 256),
      set("k", 1),
      repeat(16, [put("ghm", add(128, L("k")), at("aess", L("k"))), inc("k")]),
      ...halve(4),
      ...halve(2),
      ...halve(1),
      ...sums(2),
      ...sums(4),
      ...sums(8),
      ret("")
    ];
  }),
  ghmul: def([], (c) => {
    const { L, set, inc, at, put, x8, zeros, copy } = kit(c);
    const shifted = (k) => k === 0 ? floor(div(at("ghz", 1), 16)) : add(floor(div(at("ghz", k + 1), 16)), mul(mod(at("ghz", k), 16), 16));
    const m = (k) => at("ghm", add(L("mb"), k + 1));
    return [
      ...zeros("ghz", 16),
      set("q", 0),
      repeat(32, [
        set("xi", at("ghy", sub(16, floor(div(L("q"), 2))))),
        ifElse(eq(mod(L("q"), 2), 0), [set("n", mod(L("xi"), 16))], [set("n", floor(div(L("xi"), 16)))]),
        set("mb", mul(L("n"), 16)),
        set("rem", mul(mod(at("ghz", 16), 16), 2)),
        // (from the end, so each byte still reads the one before it unchanged)
        ...[15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2].map((k) => put("ghz", k + 1, x8(shifted(k), m(k)))),
        put("ghz", 2, x8(x8(shifted(1), at("ghr", add(L("rem"), 2))), m(1))),
        put("ghz", 1, x8(x8(shifted(0), at("ghr", add(L("rem"), 1))), m(0))),
        inc("q")
      ]),
      ...copy("ghz", "ghy"),
      ret("")
    ];
  }),
  gcmctr: def(["dir"], (c) => {
    const { L, set, inc, at, push, clear, len, x8, run, copy } = kit(c);
    const body = (src, dst) => [
      clear(dst),
      set("n", len(src)),
      set("p", 1),
      set("ctr", 2),
      repeatUntil(gt(L("p"), L("n")), [
        ...copy("gcmiv", "aess"),
        push("aess", floor(div(L("ctr"), 16777216))),
        push("aess", mod(floor(div(L("ctr"), 65536)), 256)),
        push("aess", mod(floor(div(L("ctr"), 256)), 256)),
        push("aess", mod(L("ctr"), 256)),
        run("aesenc"),
        set("k", 1),
        repeat(16, [ifThen(not(gt(add(L("p"), L("k")), add(L("n"), 1))), [push(dst, x8(at(src, sub(add(L("p"), L("k")), 1)), at("aess", L("k"))))]), inc("k")]),
        inc("p", 16),
        inc("ctr")
      ])
    ];
    return [ifElse(eq(c.arg("dir"), 1), body("gcmp", "gcmc"), body("gcmc", "gcmp")), ret("")];
  }),
  gcmtag: def([], (c) => {
    const { L, set, inc, at, put, push, clear, len, x8, run, zeros, copy } = kit(c);
    return [
      ...zeros("ghy", 16),
      set("n", len("gcmc")),
      set("p", 1),
      repeatUntil(gt(L("p"), L("n")), [
        set("k", 1),
        repeat(16, [ifThen(not(gt(add(L("p"), L("k")), add(L("n"), 1))), [put("ghy", L("k"), x8(at("ghy", L("k")), at("gcmc", sub(add(L("p"), L("k")), 1))))]), inc("k")]),
        run("ghmul"),
        inc("p", 16)
      ]),
      // the lengths block: 0 bits of extra data, then the text's length in bits (8 bytes each)
      set("bits", mul(L("n"), 8)),
      ...[0, 1, 2, 3, 4, 5, 6].map((k) => put("ghy", 16 - k, x8(at("ghy", 16 - k), mod(floor(div(L("bits"), 2 ** (8 * k))), 256)))),
      run("ghmul"),
      ...copy("gcmiv", "aess"),
      push("aess", 0),
      push("aess", 0),
      push("aess", 0),
      push("aess", 1),
      run("aesenc"),
      clear("gcmt"),
      set("k", 1),
      repeat(16, [push("gcmt", x8(at("aess", L("k")), at("ghy", L("k")))), inc("k")]),
      ret("")
    ];
  }),
  // ---- the blocks
  aesseal: def(["text", "pw", "saltiv"], (c) => {
    const { L, set, run, copy, hexOut, hexIn } = kit(c);
    return [
      run("aesinit"),
      run("bytesof", [c.arg("pw")]),
      ...copy("bytes", "pw"),
      ...hexIn(() => c.arg("saltiv"), 1, AES_SALT, "salt"),
      ...hexIn(() => c.arg("saltiv"), 2 * AES_SALT + 1, AES_IV, "gcmiv"),
      run("pbkdf2"),
      run("aesexp"),
      run("ghinit"),
      run("bytesof", [c.arg("text")]),
      ...copy("bytes", "gcmp"),
      run("gcmctr", [1]),
      run("gcmtag"),
      set("r", AES_PREFIX),
      ...hexOut("salt"),
      ...hexOut("gcmiv"),
      ...hexOut("gcmc"),
      ...hexOut("gcmt"),
      ret(L("r"))
    ];
  }),
  aesencrypt: def(["text", "pw"], (c) => {
    const { L, set } = kit(c);
    return [
      set("r", ""),
      repeat(2 * (AES_SALT + AES_IV), [set("r", join(L("r"), letterOf(random(1, 16), HEX)))]),
      ret(callR(c.helper("aesseal"), [c.arg("text"), c.arg("pw"), L("r")]))
    ];
  }),
  aesopen: def(["text", "pw"], (c) => {
    const { L, set, inc, at, len, run, copy, hexIn } = kit(c);
    const text2 = () => c.arg("text");
    const min = 2 * (AES_SALT + AES_IV + AES_TAG);
    return [
      ifThen(not(eq([1, 2, 3, 4, 5].map((i) => letterOf(i, text2())).reduce((a, b) => join(a, b)), AES_PREFIX)), [ret("")]),
      set("m", sub(lengthOf(text2()), AES_PREFIX.length)),
      ifThen(or(lt(L("m"), min), not(eq(mod(L("m"), 2), 0))), [ret("")]),
      run("aesinit"),
      set("bad", 0),
      ...hexIn(text2, AES_PREFIX.length + 1, div(L("m"), 2), "gcmin"),
      ifThen(eq(L("bad"), 1), [ret("")]),
      ...copy("gcmin", "salt", { count: AES_SALT }),
      ...copy("gcmin", "gcmiv", { from: AES_SALT + 1, count: AES_IV }),
      ...copy("gcmin", "gcmc", { from: AES_SALT + AES_IV + 1, count: sub(len("gcmin"), AES_SALT + AES_IV + AES_TAG) }),
      ...copy("gcmin", "gcmt2", { from: sub(len("gcmin"), AES_TAG - 1), count: AES_TAG }),
      run("bytesof", [c.arg("pw")]),
      ...copy("bytes", "pw"),
      run("pbkdf2"),
      run("aesexp"),
      run("ghinit"),
      run("gcmtag"),
      set("k", 1),
      repeat(AES_TAG, [ifThen(not(eq(at("gcmt", L("k")), at("gcmt2", L("k")))), [set("bad", 1)]), inc("k")]),
      ifThen(eq(L("bad"), 1), [ret("")]),
      run("gcmctr", [0]),
      ...copy("gcmp", "bytes"),
      ret(callR(c.helper("bytestext"), []))
    ];
  }),
  // ---- for tests (known answers): never added by a block
  aestest: def(["key", "block"], (c) => {
    const { L, set, run, hexIn, hexOut } = kit(c);
    return [
      run("aesinit"),
      ...hexIn(() => c.arg("key"), 1, 32, "aeskey"),
      ...hexIn(() => c.arg("block"), 1, 16, "aess"),
      run("aesexp"),
      run("aesenc"),
      set("r", ""),
      ...hexOut("aess"),
      ret(L("r"))
    ];
  }),
  gcmtest: def(["key", "iv", "data"], (c) => {
    const { L, set, run, hexIn, hexOut } = kit(c);
    return [
      run("aesinit"),
      ...hexIn(() => c.arg("key"), 1, 32, "aeskey"),
      ...hexIn(() => c.arg("iv"), 1, AES_IV, "gcmiv"),
      ...hexIn(() => c.arg("data"), 1, div(lengthOf(c.arg("data")), 2), "gcmp"),
      run("aesexp"),
      run("ghinit"),
      run("gcmctr", [1]),
      run("gcmtag"),
      set("r", ""),
      ...hexOut("gcmc"),
      ...hexOut("gcmt"),
      ret(L("r"))
    ];
  }),
  pbkdf2test: def(["pw", "salt"], (c) => {
    const { L, set, run, copy, hexIn, hexOut } = kit(c);
    return [
      run("aesinit"),
      run("bytesof", [c.arg("pw")]),
      ...copy("bytes", "pw"),
      ...hexIn(() => c.arg("salt"), 1, AES_SALT, "salt"),
      run("pbkdf2"),
      set("r", ""),
      ...hexOut("aeskey"),
      ret(L("r"))
    ];
  })
};
var AES_HELPER_NAMES = new Set(Object.keys(AES_HELPERS));

// src/compiler/passes/extras.ts
var EXTRA = {
  CHANGE_XY: "sb_motion_change_xy",
  POINT_XY: "sb_motion_point_xy",
  TO_STAGE: "sb_motion_to_stage",
  STOP_SPEAKING: "sb_looks_stop_speaking",
  PREV_COSTUME: "sb_looks_previous_costume",
  COSTUME_SIZE: "sb_looks_costume_size",
  EFFECT_VALUE: "sb_looks_effect_value",
  SHOW_SPRITE: "sb_looks_show_sprite",
  HIDE_SPRITE: "sb_looks_hide_sprite",
  SPRITE_VISIBLE: "sb_looks_sprite_visible",
  SOUND_LENGTH: "sb_sound_length",
  SOUND_EFFECT_VALUE: "sb_sound_effect_value",
  DIRECTION_TO: "sb_sensing_direction_to",
  DISTANCE_XY: "sb_sensing_distance_xy",
  DELTA_TIME: "sb_sensing_delta_time",
  FPS: "sb_sensing_fps",
  /** True when TurboWarp's compiler runs the project; false in vanilla Scratch. */
  IS_COMPILED: "sb_sensing_is_compiled"
};
var FRAME_OPS = /* @__PURE__ */ new Set([EXTRA.DELTA_TIME, EXTRA.FPS]);

// src/compiler/passes/scratch-timer.ts
var SCRATCH_TIMER = {
  PAUSE: "sb_sensing_pause_timer",
  RESUME: "sb_sensing_resume_timer",
  SET: "sb_sensing_set_timer"
};
var OWN = new Set(Object.values(SCRATCH_TIMER));

// src/compiler/passes/camera.ts
var svg = (s) => new TextEncoder().encode(s);
var CAMERA_ASSETS = {
  tiny: {
    md5: "c933b6961759d82d4eb6afaec8d3041b",
    w: 2,
    h: 2,
    bytes: svg('<svg xmlns="http://www.w3.org/2000/svg" width="2" height="2" viewBox="0 0 2 2"><rect width="2" height="2" fill="none"/></svg>')
  },
  huge: {
    md5: "9f35a897d9c9f563f03a41f83954cf5f",
    w: 480,
    h: 360,
    bytes: svg('<svg xmlns="http://www.w3.org/2000/svg" width="480" height="360" viewBox="0 0 480 360"><rect width="480" height="360" fill="none"/></svg>')
  },
  // A long black bar (1600 × 600) in the middle of a square see-through
  // costume, long enough to cover the screen's corners when the camera turns.
  bar: {
    md5: "2268b7d7de3a734c2b957349db2022f3",
    w: 1600,
    h: 1600,
    bytes: svg('<svg xmlns="http://www.w3.org/2000/svg" width="1600" height="1600" viewBox="0 0 1600 1600"><rect width="1600" height="1600" fill="none"/><rect x="0" y="500" width="1600" height="600" fill="#000"/></svg>')
  }
};

// src/compiler/passes/operators.ts
var OP = {
  NE: "sb_op_ne",
  GE: "sb_op_ge",
  LE: "sb_op_le",
  XOR: "sb_op_xor",
  TRUE: "sb_true",
  FALSE: "sb_false",
  POW: "sb_op_pow",
  IDIV: "sb_op_idiv",
  ROUND_TO: "sb_op_roundto",
  MIN: "sb_op_min",
  MAX: "sb_op_max",
  CLAMP: "sb_op_clamp",
  LERP: "sb_op_lerp",
  GCD: "sb_op_gcd",
  LCM: "sb_op_lcm",
  ATAN2: "sb_op_atan2",
  PI: "sb_pi",
  CONST: "sb_op_const",
  /** distance / direction from (x1, y1) to (x2, y2); how far to turn from one direction to another */
  DISTANCE: "sb_op_distance",
  DIRECTION_TO: "sb_op_direction_to",
  TURN_BETWEEN: "sb_op_turn_between",
  /**
   * Operators › Geometry (points are plain x, y numbers; angles are Scratch's: 0 up, 90 right).
   * ANGLE_AT: the angle at (A, B) between (C, D) and (E, F), 0 to 180. ROTATE_POINT: (A, B) turned
   * around (C, D) by E degrees, clockwise like "turn right", as a vector "x,y". CLOSEST_ON_SEGMENT: the
   * point of the line from (C, D) to (E, F) nearest (A, B), as a vector. SEGMENTS_CROSS: whether the
   * line (A, B)–(C, D) meets the line (E, F)–(G, H) (touching counts).
   */
  ANGLE_AT: "sb_geo_angle_at",
  ROTATE_POINT: "sb_geo_rotate_point",
  CLOSEST_ON_SEGMENT: "sb_geo_closest_on_segment",
  SEGMENTS_CROSS: "sb_geo_segments_cross",
  /** Extra math functions; field OPERATOR is cbrt, sign, log2, frac or "2 ^". */
  MATH: "sb_op_math",
  IS_NUMBER: "sb_op_isnumber",
  NEWLINE: "sb_newline",
  TAB: "sb_tab",
  INDEX_OF: "sb_op_indexof",
  LAST_INDEX_OF: "sb_op_lastindexof",
  LETTERS: "sb_op_letters",
  STARTS_WITH: "sb_op_startswith",
  ENDS_WITH: "sb_op_endswith",
  REPLACE_ALL: "sb_op_replaceall",
  REPLACE_FIRST: "sb_op_replacefirst",
  UPPER: "sb_op_upper",
  LOWER: "sb_op_lower",
  REVERSE: "sb_op_reverse",
  REPEAT_TEXT: "sb_op_repeattext",
  COUNT: "sb_op_count",
  SPLIT_ITEM: "sb_op_splititem",
  TRIM: "sb_op_trim",
  BIT_AND: "sb_op_bitand",
  BIT_OR: "sb_op_bitor",
  BIT_XOR: "sb_op_bitxor",
  BIT_NOT: "sb_op_bitnot",
  SHL: "sb_op_shl",
  SHR: "sb_op_shr",
  // Strings+ library
  CAPITALIZE: "sb_str_capitalize",
  PAD_START: "sb_str_padstart",
  PAD_END: "sb_str_padend",
  INSERT: "sb_str_insert",
  DELETE: "sb_str_delete",
  WORD: "sb_str_word",
  WORD_COUNT: "sb_str_wordcount",
  BETWEEN: "sb_str_between",
  // Math+ library
  MAP: "sb_math_map",
  WRAP: "sb_math_wrap",
  ROUND_STEP: "sb_math_roundstep",
  FACTORIAL: "sb_math_factorial",
  IS_PRIME: "sb_math_isprime",
  SEEDED_RANDOM: "sb_math_seeded",
  NOISE: "sb_math_noise",
  /**
   * Smooth gradient noise, 0 to 1 (noiseHelper below). Slots: A x, B y, C seed, D z (the same names in all of them,
   * so "Swap for" keeps each in its place), then in NOISE_FRACTAL E layers, F roughness, G zoom, and field DIM (2D or
   * 3D): layers of noise, each twice as fine; z unused in 2D.
   */
  NOISE2: "sb_math_noise2",
  NOISE3: "sb_math_noise3",
  NOISE_FRACTAL: "sb_math_fractalnoise",
  /** Fields TYPE (linear, sine, quad…) and DIR (in, out, inout, outin). */
  EASE: "sb_math_ease",
  TWEEN: "sb_math_tween",
  // Strings+: codes and encodings (field FORMAT: base64, URL, hex), formatting and case styles (field STYLE)
  UNICODE: "sb_str_unicode",
  FROM_UNICODE: "sb_str_fromunicode",
  ENCODE: "sb_str_encode",
  DECODE: "sb_str_decode",
  TO_NUMBERS: "sb_str_tonumbers",
  FROM_NUMBERS: "sb_str_fromnumbers",
  FORMAT: "sb_str_format",
  CASE: "sb_str_case",
  // Math+
  ROOT: "sb_math_root",
  LOG_BASE: "sb_math_logbase",
  E: "sb_math_e",
  TRUNC: "sb_math_trunc",
  IS_INT: "sb_math_isint",
  BASE: "sb_math_base",
  // more bits, and a colour as a value
  USHR: "sb_op_ushr",
  ROTL: "sb_op_rotl",
  ROTR: "sb_op_rotr",
  TO_BINARY: "sb_op_tobinary",
  FROM_BINARY: "sb_op_frombinary",
  COLOUR: "sb_op_colour",
  /** "A === B": exactly the same text, capitals count (Scratch's = ignores them). */
  STR_EXACT: "sb_str_exact",
  /** "(a) == (b) ignoring case": text compared with capitals counted the same (Scratch's own = does that). */
  STR_ICASE: "sb_str_icase"
};
var OP_INPUTS = {
  [OP.NE]: ["A", "B"],
  [OP.GE]: ["A", "B"],
  [OP.LE]: ["A", "B"],
  [OP.XOR]: ["A", "B"],
  [OP.TRUE]: [],
  [OP.FALSE]: [],
  [OP.PI]: [],
  [OP.NEWLINE]: [],
  [OP.TAB]: [],
  [OP.POW]: ["A", "B"],
  [OP.IDIV]: ["A", "B"],
  [OP.ROUND_TO]: ["A", "B"],
  [OP.MIN]: ["A", "B"],
  [OP.MAX]: ["A", "B"],
  [OP.CLAMP]: ["A", "B", "C"],
  [OP.LERP]: ["A", "B", "C"],
  [OP.DISTANCE]: ["A", "B", "C", "D"],
  [OP.DIRECTION_TO]: ["A", "B", "C", "D"],
  [OP.TURN_BETWEEN]: ["A", "B"],
  [OP.ANGLE_AT]: ["A", "B", "C", "D", "E", "F"],
  [OP.ROTATE_POINT]: ["A", "B", "C", "D", "E"],
  [OP.CLOSEST_ON_SEGMENT]: ["A", "B", "C", "D", "E", "F"],
  [OP.SEGMENTS_CROSS]: ["A", "B", "C", "D", "E", "F", "G", "H"],
  [OP.GCD]: ["A", "B"],
  [OP.LCM]: ["A", "B"],
  [OP.ATAN2]: ["A", "B"],
  [OP.MATH]: ["A"],
  [OP.IS_NUMBER]: ["A"],
  [OP.INDEX_OF]: ["A", "B"],
  [OP.LAST_INDEX_OF]: ["A", "B"],
  [OP.LETTERS]: ["A", "B", "C"],
  [OP.STARTS_WITH]: ["A", "B"],
  [OP.ENDS_WITH]: ["A", "B"],
  [OP.REPLACE_ALL]: ["A", "B", "C"],
  [OP.REPLACE_FIRST]: ["A", "B", "C"],
  [OP.UPPER]: ["A"],
  [OP.LOWER]: ["A"],
  [OP.REVERSE]: ["A"],
  [OP.REPEAT_TEXT]: ["A", "B"],
  [OP.COUNT]: ["A", "B"],
  [OP.SPLIT_ITEM]: ["A", "B", "C"],
  [OP.TRIM]: ["A"],
  [OP.BIT_AND]: ["A", "B"],
  [OP.BIT_OR]: ["A", "B"],
  [OP.BIT_XOR]: ["A", "B"],
  [OP.BIT_NOT]: ["A"],
  [OP.SHL]: ["A", "B"],
  [OP.SHR]: ["A", "B"],
  [OP.CAPITALIZE]: ["A"],
  [OP.PAD_START]: ["A", "B", "C"],
  [OP.PAD_END]: ["A", "B", "C"],
  [OP.INSERT]: ["A", "B", "C"],
  [OP.DELETE]: ["A", "B", "C"],
  [OP.WORD]: ["A", "B"],
  [OP.WORD_COUNT]: ["A"],
  [OP.BETWEEN]: ["A", "B", "C"],
  [OP.MAP]: ["A", "B", "C", "D", "E"],
  [OP.WRAP]: ["A", "B", "C"],
  [OP.ROUND_STEP]: ["A", "B"],
  [OP.FACTORIAL]: ["A"],
  [OP.IS_PRIME]: ["A"],
  [OP.SEEDED_RANDOM]: ["A", "B", "C"],
  [OP.NOISE]: ["A"],
  [OP.NOISE2]: ["A", "B", "C"],
  [OP.NOISE3]: ["A", "B", "C", "D"],
  [OP.NOISE_FRACTAL]: ["A", "B", "C", "D", "E", "F", "G"],
  [OP.EASE]: ["A"],
  [OP.TWEEN]: ["A", "B", "C"],
  [OP.UNICODE]: ["A"],
  [OP.FROM_UNICODE]: ["A"],
  [OP.ENCODE]: ["A"],
  [OP.DECODE]: ["A"],
  [OP.TO_NUMBERS]: ["A"],
  [OP.FROM_NUMBERS]: ["A"],
  [OP.FORMAT]: ["A"],
  [OP.CASE]: ["A"],
  [OP.ROOT]: ["A", "B"],
  [OP.LOG_BASE]: ["A", "B"],
  [OP.E]: [],
  [OP.CONST]: [],
  [OP.TRUNC]: ["A"],
  [OP.IS_INT]: ["A"],
  [OP.BASE]: ["A", "B", "C"],
  [OP.USHR]: ["A", "B"],
  [OP.ROTL]: ["A", "B"],
  [OP.ROTR]: ["A", "B"],
  [OP.TO_BINARY]: ["A"],
  [OP.FROM_BINARY]: ["A"],
  [OP.COLOUR]: ["A"],
  [OP.STR_EXACT]: ["A", "B"],
  [OP.STR_ICASE]: ["A", "B"],
  // Operators › Crypto (crypto.ts)
  ...CRYPTO_INPUTS,
  // encrypt / decrypt with a password, in plain Scratch (crypto-aes.ts; Nova projects: crypto-more.ts)
  ...AES_INPUTS
};
var TRUE = "true";
var FALSE = "false";
var TWO32 = 4294967296;
var GEO_EPS = 1e-9;
var v3 = varReporter;
var finite = (x) => lt(mathop("abs", x), "Infinity");
var isSpace = (ch) => or(or(eq(ch(), " "), eq(ch(), "	")), or(eq(ch(), "\n"), eq(ch(), "\r")));
var HELPERS = {
  min: { args: ["a", "b"], body: (c) => [ifThen(lt(c.arg("b"), c.arg("a")), [ret(c.arg("b"))]), ret(c.arg("a"))] },
  max: { args: ["a", "b"], body: (c) => [ifThen(gt(c.arg("b"), c.arg("a")), [ret(c.arg("b"))]), ret(c.arg("a"))] },
  clamp: {
    args: ["x", "lo", "hi"],
    body: (c) => [
      ifThen(lt(c.arg("x"), c.arg("lo")), [ret(c.arg("lo"))]),
      ifThen(gt(c.arg("x"), c.arg("hi")), [ret(c.arg("hi"))]),
      ret(c.arg("x"))
    ]
  },
  lerp: { args: ["a", "b", "t"], body: (c) => [ret(add(c.arg("a"), mul(sub(c.arg("b"), c.arg("a")), c.arg("t"))))] },
  frac: { args: ["x"], body: (c) => [ret(sub(c.arg("x"), mathop("floor", c.arg("x"))))] },
  sign: {
    args: ["x"],
    body: (c) => [ifThen(gt(c.arg("x"), 0), [ret(1)]), ifThen(lt(c.arg("x"), 0), [ret(-1)]), ret(0)]
  },
  // Whole-number powers multiply exactly (2 ** 10 = 1024, not 1023.9999999999998).
  pow: {
    args: ["a", "b"],
    locals: ["r", "n"],
    body: (c) => [
      ifThen(and(eq(c.arg("b"), round(c.arg("b"))), lt(mathop("abs", c.arg("b")), 1025)), [
        setVariable(c.local("r"), 1),
        repeat(mathop("abs", c.arg("b")), [setVariable(c.local("r"), mul(v3(c.local("r")), c.arg("a")))]),
        ifThen(lt(c.arg("b"), 0), [ret(div(1, v3(c.local("r"))))]),
        ret(v3(c.local("r")))
      ]),
      ifThen(eq(c.arg("a"), 0), [ifThen(lt(c.arg("b"), 0), [ret(div(1, 0))]), ret(0)]),
      ifThen(lt(c.arg("a"), 0), [
        // a big whole power of a negative base: odd powers are negative
        ifThen(eq(c.arg("b"), round(c.arg("b"))), [
          setVariable(c.local("r"), mathop("e ^", mul(c.arg("b"), mathop("ln", mathop("abs", c.arg("a")))))),
          ifThen(eq(mod(c.arg("b"), 2), 1), [ret(sub(0, v3(c.local("r"))))]),
          ret(v3(c.local("r")))
        ]),
        // a fractional power has no real answer: NaN, like JavaScript (0 / 0)
        ret(div(0, 0))
      ]),
      ret(mathop("e ^", mul(c.arg("b"), mathop("ln", c.arg("a")))))
    ]
  },
  cbrt: {
    args: ["x"],
    locals: ["r"],
    body: (c) => [
      ifThen(eq(c.arg("x"), 0), [ret(0)]),
      setVariable(c.local("r"), mathop("e ^", div(mathop("ln", mathop("abs", c.arg("x"))), 3))),
      // One Newton step makes perfect cubes exact (cbrt 27 = 3).
      setVariable(c.local("r"), sub(v3(c.local("r")), div(sub(mul(mul(v3(c.local("r")), v3(c.local("r"))), v3(c.local("r"))), mathop("abs", c.arg("x"))), mul(3, mul(v3(c.local("r")), v3(c.local("r"))))))),
      ifThen(lt(c.arg("x"), 0), [ret(sub(0, v3(c.local("r"))))]),
      ret(v3(c.local("r")))
    ]
  },
  gcd: {
    args: ["a", "b"],
    locals: ["x", "y", "t"],
    body: (c) => [
      // (Infinity: no answer, and the loop would never end)
      ifThen(not(and(finite(c.arg("a")), finite(c.arg("b")))), [ret(div(0, 0))]),
      setVariable(c.local("x"), mathop("abs", round(c.arg("a")))),
      setVariable(c.local("y"), mathop("abs", round(c.arg("b")))),
      repeatUntil(eq(v3(c.local("y")), 0), [
        setVariable(c.local("t"), mod(v3(c.local("x")), v3(c.local("y")))),
        setVariable(c.local("x"), v3(c.local("y"))),
        setVariable(c.local("y"), v3(c.local("t")))
      ]),
      ret(v3(c.local("x")))
    ]
  },
  lcm: {
    args: ["a", "b"],
    body: (c) => [
      ifThen(or(eq(c.arg("a"), 0), eq(c.arg("b"), 0)), [ret(0)]),
      ret(mathop("abs", div(mul(round(c.arg("a")), round(c.arg("b"))), callR(c.helper("gcd"), [c.arg("a"), c.arg("b")]))))
    ]
  },
  // Degrees, like Scratch; same quadrants as JavaScript's Math.atan2.
  distance: {
    args: ["x1", "y1", "x2", "y2"],
    locals: ["dx", "dy"],
    body: (c) => [
      setVariable(c.local("dx"), sub(c.arg("x2"), c.arg("x1"))),
      setVariable(c.local("dy"), sub(c.arg("y2"), c.arg("y1"))),
      ret(mathop("sqrt", add(mul(v3(c.local("dx")), v3(c.local("dx"))), mul(v3(c.local("dy")), v3(c.local("dy"))))))
    ]
  },
  atan2: {
    args: ["y", "x"],
    body: (c) => [
      ifThen(gt(c.arg("x"), 0), [ret(mathop("atan", div(c.arg("y"), c.arg("x"))))]),
      ifThen(lt(c.arg("x"), 0), [
        ifThen(lt(c.arg("y"), 0), [ret(sub(mathop("atan", div(c.arg("y"), c.arg("x"))), 180))]),
        ret(add(mathop("atan", div(c.arg("y"), c.arg("x"))), 180))
      ]),
      ifThen(gt(c.arg("y"), 0), [ret(90)]),
      ifThen(lt(c.arg("y"), 0), [ret(-90)]),
      ret(0)
    ]
  },
  // ---- geometry (Operators › Geometry). Points come back as vectors: "x,y".
  // the angle at b between a and c, 0 to 180 (0 when a or c is b): |atan2(u × v, u · v)|
  geoangle: {
    args: ["bx", "by", "ax", "ay", "cx", "cy"],
    locals: ["ux", "uy", "vx", "vy"],
    body: (c) => {
      const L = (n) => v3(c.local(n));
      return [
        setVariable(c.local("ux"), sub(c.arg("ax"), c.arg("bx"))),
        setVariable(c.local("uy"), sub(c.arg("ay"), c.arg("by"))),
        setVariable(c.local("vx"), sub(c.arg("cx"), c.arg("bx"))),
        setVariable(c.local("vy"), sub(c.arg("cy"), c.arg("by"))),
        ret(mathop("abs", callR(c.helper("atan2"), [
          sub(mul(L("ux"), L("vy")), mul(L("uy"), L("vx"))),
          add(mul(L("ux"), L("vx")), mul(L("uy"), L("vy")))
        ])))
      ];
    }
  },
  // (px, py) turned around (cx, cy) by deg degrees, clockwise (like "turn right": Scratch's y is up)
  georotate: {
    args: ["px", "py", "cx", "cy", "deg"],
    locals: ["dx", "dy", "cos", "sin"],
    body: (c) => {
      const L = (n) => v3(c.local(n));
      return [
        setVariable(c.local("dx"), sub(c.arg("px"), c.arg("cx"))),
        setVariable(c.local("dy"), sub(c.arg("py"), c.arg("cy"))),
        setVariable(c.local("cos"), mathop("cos", c.arg("deg"))),
        setVariable(c.local("sin"), mathop("sin", c.arg("deg"))),
        ret(join(
          add(c.arg("cx"), add(mul(L("dx"), L("cos")), mul(L("dy"), L("sin")))),
          join(",", add(c.arg("cy"), sub(mul(L("dy"), L("cos")), mul(L("dx"), L("sin")))))
        ))
      ];
    }
  },
  // the point of the line from a to b nearest p (its ends when p is past them; a when a = b)
  geoclosest: {
    args: ["px", "py", "ax", "ay", "bx", "by"],
    locals: ["dx", "dy", "l", "t"],
    body: (c) => {
      const L = (n) => v3(c.local(n));
      const point = (x, y) => ret(join(add(c.arg(x), 0), join(",", add(c.arg(y), 0))));
      return [
        setVariable(c.local("dx"), sub(c.arg("bx"), c.arg("ax"))),
        setVariable(c.local("dy"), sub(c.arg("by"), c.arg("ay"))),
        setVariable(c.local("l"), add(mul(L("dx"), L("dx")), mul(L("dy"), L("dy")))),
        ifThen(eq(L("l"), 0), [point("ax", "ay")]),
        setVariable(c.local("t"), div(add(mul(sub(c.arg("px"), c.arg("ax")), L("dx")), mul(sub(c.arg("py"), c.arg("ay")), L("dy"))), L("l"))),
        ifThen(not(gt(L("t"), 0)), [point("ax", "ay")]),
        ifThen(not(lt(L("t"), 1)), [point("bx", "by")]),
        ret(join(add(c.arg("ax"), mul(L("t"), L("dx"))), join(",", add(c.arg("ay"), mul(L("t"), L("dy"))))))
      ];
    }
  },
  // whether r is in the box with corners p and q (a little either side counts)
  geoinbox: {
    args: ["px", "py", "qx", "qy", "rx", "ry"],
    body: (c) => {
      const outside = (p, q, r) => or(
        lt(c.arg(r), sub(callR(c.helper("min"), [c.arg(p), c.arg(q)]), GEO_EPS)),
        gt(c.arg(r), add(callR(c.helper("max"), [c.arg(p), c.arg(q)]), GEO_EPS))
      );
      return [ifThen(or(outside("px", "qx", "rx"), outside("py", "qy", "ry")), [ret(FALSE)]), ret(TRUE)];
    }
  },
  // whether the line a–b meets the line c–d: each one's ends are on either side of the other, or an end
  // is on the other line (touching at an end counts, and so do lines on top of each other)
  geocross: {
    args: ["ax", "ay", "bx", "by", "cx", "cy", "dx", "dy"],
    locals: ["o1", "o2", "o3", "o4"],
    body: (c) => {
      const L = (n) => v3(c.local(n));
      const side = (o, p, q) => sub(
        mul(sub(c.arg(`${p}x`), c.arg(`${o}x`)), sub(c.arg(`${q}y`), c.arg(`${o}y`))),
        mul(sub(c.arg(`${p}y`), c.arg(`${o}y`)), sub(c.arg(`${q}x`), c.arg(`${o}x`)))
      );
      const sides = [["o1", "a", "b", "c"], ["o2", "a", "b", "d"], ["o3", "c", "d", "a"], ["o4", "c", "d", "b"]];
      const onLine = (o, p, q, r) => ifThen(eq(L(o), 0), [
        ifThen(eq(callR(c.helper("geoinbox"), [c.arg(`${p}x`), c.arg(`${p}y`), c.arg(`${q}x`), c.arg(`${q}y`), c.arg(`${r}x`), c.arg(`${r}y`)]), TRUE), [ret(TRUE)])
      ]);
      return [
        ...sides.flatMap(([o, p, q, r]) => [
          setVariable(c.local(o), side(p, q, r)),
          ifThen(lt(mathop("abs", L(o)), GEO_EPS), [setVariable(c.local(o), 0)])
        ]),
        ifThen(and(lt(mul(L("o1"), L("o2")), 0), lt(mul(L("o3"), L("o4")), 0)), [ret(TRUE)]),
        ...sides.map(([o, p, q, r]) => onLine(o, p, q, r)),
        ret(FALSE)
      ];
    }
  },
  // ---- text (1-based positions and 0 for "not found", like Scratch's own text blocks;
  // matching ignores case, like Scratch's `=`)
  indexof: {
    args: ["needle", "text"],
    locals: ["i", "j", "ok"],
    body: (c) => [
      ifThen(eq(lengthOf(c.arg("needle")), 0), [ret(0)]),
      setVariable(c.local("i"), 0),
      repeat(add(sub(lengthOf(c.arg("text")), lengthOf(c.arg("needle"))), 1), [
        changeVariable(c.local("i"), 1),
        setVariable(c.local("ok"), 1),
        setVariable(c.local("j"), 0),
        repeatUntil(or(eq(v3(c.local("ok")), 0), not(lt(v3(c.local("j")), lengthOf(c.arg("needle"))))), [
          changeVariable(c.local("j"), 1),
          ifThen(not(eq(letterOf(add(v3(c.local("i")), sub(v3(c.local("j")), 1)), c.arg("text")), letterOf(v3(c.local("j")), c.arg("needle")))), [
            setVariable(c.local("ok"), 0)
          ])
        ]),
        ifThen(eq(v3(c.local("ok")), 1), [ret(v3(c.local("i")))])
      ]),
      ret(0)
    ]
  },
  lastindexof: {
    args: ["needle", "text"],
    locals: ["i", "j", "ok"],
    body: (c) => [
      ifThen(eq(lengthOf(c.arg("needle")), 0), [ret(0)]),
      setVariable(c.local("i"), add(sub(lengthOf(c.arg("text")), lengthOf(c.arg("needle"))), 2)),
      repeat(add(sub(lengthOf(c.arg("text")), lengthOf(c.arg("needle"))), 1), [
        changeVariable(c.local("i"), -1),
        setVariable(c.local("ok"), 1),
        setVariable(c.local("j"), 0),
        repeatUntil(or(eq(v3(c.local("ok")), 0), not(lt(v3(c.local("j")), lengthOf(c.arg("needle"))))), [
          changeVariable(c.local("j"), 1),
          ifThen(not(eq(letterOf(add(v3(c.local("i")), sub(v3(c.local("j")), 1)), c.arg("text")), letterOf(v3(c.local("j")), c.arg("needle")))), [
            setVariable(c.local("ok"), 0)
          ])
        ]),
        ifThen(eq(v3(c.local("ok")), 1), [ret(v3(c.local("i")))])
      ]),
      ret(0)
    ]
  },
  letters: {
    args: ["from", "to", "text"],
    locals: ["i", "r"],
    body: (c) => [
      setVariable(c.local("r"), ""),
      setVariable(c.local("i"), sub(c.arg("from"), 1)),
      repeat(add(sub(c.arg("to"), c.arg("from")), 1), [
        changeVariable(c.local("i"), 1),
        setVariable(c.local("r"), join(v3(c.local("r")), letterOf(v3(c.local("i")), c.arg("text"))))
      ]),
      ret(v3(c.local("r")))
    ]
  },
  startswith: {
    args: ["text", "start"],
    body: (c) => [
      ifThen(gt(lengthOf(c.arg("start")), lengthOf(c.arg("text"))), [ret(FALSE)]),
      ifThen(eq(callR(c.helper("letters"), [1, lengthOf(c.arg("start")), c.arg("text")]), c.arg("start")), [ret(TRUE)]),
      ret(FALSE)
    ]
  },
  endswith: {
    args: ["text", "end"],
    body: (c) => [
      ifThen(gt(lengthOf(c.arg("end")), lengthOf(c.arg("text"))), [ret(FALSE)]),
      ifThen(eq(callR(c.helper("letters"), [add(sub(lengthOf(c.arg("text")), lengthOf(c.arg("end"))), 1), lengthOf(c.arg("text")), c.arg("text")]), c.arg("end")), [ret(TRUE)]),
      ret(FALSE)
    ]
  },
  replace: {
    // replace all (all = 1) or the first match only (all = 0)
    args: ["text", "find", "with", "all"],
    locals: ["i", "r", "done"],
    body: (c) => [
      ifThen(eq(lengthOf(c.arg("find")), 0), [ret(c.arg("text"))]),
      setVariable(c.local("r"), ""),
      setVariable(c.local("i"), 1),
      setVariable(c.local("done"), 0),
      repeatUntil(gt(v3(c.local("i")), lengthOf(c.arg("text"))), [
        ifElse(and(eq(v3(c.local("done")), 0), eq(callR(c.helper("letters"), [v3(c.local("i")), add(v3(c.local("i")), sub(lengthOf(c.arg("find")), 1)), c.arg("text")]), c.arg("find"))), [
          setVariable(c.local("r"), join(v3(c.local("r")), c.arg("with"))),
          changeVariable(c.local("i"), lengthOf(c.arg("find"))),
          ifThen(eq(c.arg("all"), 0), [setVariable(c.local("done"), 1)])
        ], [
          setVariable(c.local("r"), join(v3(c.local("r")), letterOf(v3(c.local("i")), c.arg("text")))),
          changeVariable(c.local("i"), 1)
        ])
      ]),
      ret(v3(c.local("r")))
    ]
  },
  // `item # of` ignores case, so it finds "a" or "A" in the lowercase list; the
  // index then picks the letter from the other case's list.
  upper: {
    args: ["text"],
    locals: ["i", "r", "k"],
    lists: { lower: [..."abcdefghijklmnopqrstuvwxyz"], upper: [..."ABCDEFGHIJKLMNOPQRSTUVWXYZ"] },
    body: (c) => caseBody(c, "upper")
  },
  lower: {
    args: ["text"],
    locals: ["i", "r", "k"],
    lists: { lower: [..."abcdefghijklmnopqrstuvwxyz"], upper: [..."ABCDEFGHIJKLMNOPQRSTUVWXYZ"] },
    body: (c) => caseBody(c, "lower")
  },
  reverse: {
    args: ["text"],
    locals: ["i", "r"],
    body: (c) => [
      setVariable(c.local("r"), ""),
      setVariable(c.local("i"), lengthOf(c.arg("text"))),
      repeat(lengthOf(c.arg("text")), [
        setVariable(c.local("r"), join(v3(c.local("r")), letterOf(v3(c.local("i")), c.arg("text")))),
        changeVariable(c.local("i"), -1)
      ]),
      ret(v3(c.local("r")))
    ]
  },
  repeattext: {
    args: ["text", "times"],
    locals: ["r"],
    body: (c) => [
      setVariable(c.local("r"), ""),
      repeat(c.arg("times"), [setVariable(c.local("r"), join(v3(c.local("r")), c.arg("text")))]),
      ret(v3(c.local("r")))
    ]
  },
  count: {
    // non-overlapping matches of `find` in `text`
    args: ["find", "text"],
    locals: ["i", "n"],
    body: (c) => [
      ifThen(eq(lengthOf(c.arg("find")), 0), [ret(0)]),
      setVariable(c.local("n"), 0),
      setVariable(c.local("i"), 1),
      repeatUntil(gt(add(v3(c.local("i")), sub(lengthOf(c.arg("find")), 1)), lengthOf(c.arg("text"))), [
        ifElse(eq(callR(c.helper("letters"), [v3(c.local("i")), add(v3(c.local("i")), sub(lengthOf(c.arg("find")), 1)), c.arg("text")]), c.arg("find")), [
          changeVariable(c.local("n"), 1),
          changeVariable(c.local("i"), lengthOf(c.arg("find")))
        ], [changeVariable(c.local("i"), 1)])
      ]),
      ret(v3(c.local("n")))
    ]
  },
  splititem: {
    // item `index` (1-based) of `text` cut at each `sep` (any length; empty: each letter is an item)
    args: ["index", "text", "sep"],
    locals: ["i", "n", "r", "L", "hit"],
    body: (c) => {
      const i = () => v3(c.local("i")), L = () => v3(c.local("L"));
      return [
        ifThen(eq(lengthOf(c.arg("sep")), 0), [ret(letterOf(c.arg("index"), c.arg("text")))]),
        setVariable(c.local("L"), lengthOf(c.arg("sep"))),
        setVariable(c.local("n"), 1),
        setVariable(c.local("r"), ""),
        setVariable(c.local("i"), 1),
        repeatUntil(gt(i(), lengthOf(c.arg("text"))), [
          // (the whole separator is only read when its first letter is there)
          setVariable(c.local("hit"), 0),
          ifThen(eq(letterOf(i(), c.arg("text")), letterOf(1, c.arg("sep"))), [
            ifElse(eq(L(), 1), [setVariable(c.local("hit"), 1)], [
              ifThen(eq(callR(c.helper("letters"), [i(), add(i(), sub(L(), 1)), c.arg("text")]), c.arg("sep")), [setVariable(c.local("hit"), 1)])
            ])
          ]),
          ifElse(eq(v3(c.local("hit")), 1), [
            ifThen(eq(v3(c.local("n")), c.arg("index")), [ret(v3(c.local("r")))]),
            changeVariable(c.local("n"), 1),
            setVariable(c.local("r"), ""),
            changeVariable(c.local("i"), L())
          ], [
            setVariable(c.local("r"), join(v3(c.local("r")), letterOf(i(), c.arg("text")))),
            changeVariable(c.local("i"), 1)
          ])
        ]),
        ifThen(eq(v3(c.local("n")), c.arg("index")), [ret(v3(c.local("r")))]),
        ret("")
      ];
    }
  },
  trim: {
    args: ["text"],
    locals: ["a", "b"],
    body: (c) => [
      setVariable(c.local("a"), 1),
      setVariable(c.local("b"), lengthOf(c.arg("text"))),
      repeatUntil(or(gt(v3(c.local("a")), v3(c.local("b"))), not(isSpace(() => letterOf(v3(c.local("a")), c.arg("text"))))), [changeVariable(c.local("a"), 1)]),
      repeatUntil(or(lt(v3(c.local("b")), v3(c.local("a"))), not(isSpace(() => letterOf(v3(c.local("b")), c.arg("text"))))), [changeVariable(c.local("b"), -1)]),
      ret(callR(c.helper("letters"), [v3(c.local("a")), v3(c.local("b")), c.arg("text")]))
    ]
  },
  // ---- 32-bit integers, like JavaScript's | & ^ ~ << >>
  int32: {
    args: ["x"],
    locals: ["t"],
    body: (c) => [
      // (Infinity is 0, like JavaScript)
      ifThen(not(finite(c.arg("x"))), [ret(0)]),
      // truncate toward zero, wrap into 0 .. 2^32 - 1, then into -2^31 .. 2^31 - 1
      ifElse(lt(c.arg("x"), 0), [setVariable(c.local("t"), mathop("ceiling", c.arg("x")))], [setVariable(c.local("t"), mathop("floor", c.arg("x")))]),
      setVariable(c.local("t"), mod(v3(c.local("t")), TWO32)),
      ifThen(not(lt(v3(c.local("t")), 2147483648)), [ret(sub(v3(c.local("t")), TWO32))]),
      ret(v3(c.local("t")))
    ]
  },
  bits: {
    // op 1 = and, 2 = or, 3 = xor, bit by bit over 32 bits
    args: ["a", "b", "op"],
    locals: ["x", "y", "r", "p", "bx", "by"],
    body: (c) => [
      setVariable(c.local("x"), mod(callR(c.helper("int32"), [c.arg("a")]), TWO32)),
      setVariable(c.local("y"), mod(callR(c.helper("int32"), [c.arg("b")]), TWO32)),
      setVariable(c.local("r"), 0),
      setVariable(c.local("p"), 1),
      repeat(32, [
        setVariable(c.local("bx"), mod(v3(c.local("x")), 2)),
        setVariable(c.local("by"), mod(v3(c.local("y")), 2)),
        ifThen(or(
          or(
            and(eq(c.arg("op"), 1), eq(add(v3(c.local("bx")), v3(c.local("by"))), 2)),
            and(eq(c.arg("op"), 2), gt(add(v3(c.local("bx")), v3(c.local("by"))), 0))
          ),
          and(eq(c.arg("op"), 3), eq(add(v3(c.local("bx")), v3(c.local("by"))), 1))
        ), [
          changeVariable(c.local("r"), v3(c.local("p")))
        ]),
        setVariable(c.local("x"), div(sub(v3(c.local("x")), v3(c.local("bx"))), 2)),
        setVariable(c.local("y"), div(sub(v3(c.local("y")), v3(c.local("by"))), 2)),
        setVariable(c.local("p"), mul(v3(c.local("p")), 2))
      ]),
      ret(callR(c.helper("int32"), [v3(c.local("r"))]))
    ]
  },
  bitnot: { args: ["x"], body: (c) => [ret(sub(sub(0, callR(c.helper("int32"), [c.arg("x")])), 1))] },
  shl: {
    args: ["a", "n"],
    locals: ["r"],
    body: (c) => [
      setVariable(c.local("r"), mod(callR(c.helper("int32"), [c.arg("a")]), TWO32)),
      repeat(mod(callR(c.helper("int32"), [c.arg("n")]), 32), [setVariable(c.local("r"), mod(mul(v3(c.local("r")), 2), TWO32))]),
      ret(callR(c.helper("int32"), [v3(c.local("r"))]))
    ]
  },
  shr: {
    args: ["a", "n"],
    locals: ["r"],
    body: (c) => [
      setVariable(c.local("r"), callR(c.helper("int32"), [c.arg("a")])),
      repeat(mod(callR(c.helper("int32"), [c.arg("n")]), 32), [setVariable(c.local("r"), mathop("floor", div(v3(c.local("r")), 2)))]),
      ret(v3(c.local("r")))
    ]
  }
};
Object.assign(HELPERS, {
  capitalize: {
    args: ["text"],
    body: (c) => [ret(join(callR(c.helper("upper"), [letterOf(1, c.arg("text"))]), callR(c.helper("letters"), [2, lengthOf(c.arg("text")), c.arg("text")])))]
  },
  pad: {
    // side 0 = start, 1 = end
    // (exactly that long, like JavaScript's padStart: "7" to 4 with "ab" is "aba7", the fill cut short)
    args: ["text", "len", "with", "side"],
    locals: ["r", "n"],
    body: (c) => [
      ifThen(eq(lengthOf(c.arg("with")), 0), [ret(c.arg("text"))]),
      setVariable(c.local("n"), mathop("floor", c.arg("len"))),
      // (a million letters at most)
      ifThen(gt(v3(c.local("n")), 1e6), [setVariable(c.local("n"), 1e6)]),
      // n: how many fill letters
      setVariable(c.local("n"), sub(v3(c.local("n")), lengthOf(c.arg("text")))),
      ifThen(not(gt(v3(c.local("n")), 0)), [ret(c.arg("text"))]),
      setVariable(c.local("r"), ""),
      repeat(mathop("floor", div(v3(c.local("n")), lengthOf(c.arg("with")))), [setVariable(c.local("r"), join(v3(c.local("r")), c.arg("with")))]),
      setVariable(c.local("r"), join(v3(c.local("r")), callR(c.helper("letters"), [1, mod(v3(c.local("n")), lengthOf(c.arg("with"))), c.arg("with")]))),
      ifThen(eq(c.arg("side"), 0), [ret(join(v3(c.local("r")), c.arg("text")))]),
      ret(join(c.arg("text"), v3(c.local("r"))))
    ]
  },
  insert: {
    args: ["what", "at", "text"],
    body: (c) => [ret(join(
      join(
        callR(c.helper("letters"), [1, sub(c.arg("at"), 1), c.arg("text")]),
        c.arg("what")
      ),
      callR(c.helper("letters"), [c.arg("at"), lengthOf(c.arg("text")), c.arg("text")])
    ))]
  },
  deleteletters: {
    args: ["from", "to", "text"],
    body: (c) => [ret(join(
      callR(c.helper("letters"), [1, sub(c.arg("from"), 1), c.arg("text")]),
      callR(c.helper("letters"), [add(c.arg("to"), 1), lengthOf(c.arg("text")), c.arg("text")])
    ))]
  },
  wordcount: {
    args: ["text"],
    locals: ["i", "n", "in"],
    body: (c) => [
      setVariable(c.local("n"), 0),
      setVariable(c.local("in"), 0),
      setVariable(c.local("i"), 0),
      repeat(lengthOf(c.arg("text")), [
        changeVariable(c.local("i"), 1),
        ifElse(eq(letterOf(v3(c.local("i")), c.arg("text")), " "), [setVariable(c.local("in"), 0)], [
          ifThen(eq(v3(c.local("in")), 0), [changeVariable(c.local("n"), 1), setVariable(c.local("in"), 1)])
        ])
      ]),
      ret(v3(c.local("n")))
    ]
  },
  word: {
    // the n-th word (spaces between words, however many)
    args: ["n", "text"],
    locals: ["i", "k", "r", "in"],
    body: (c) => [
      setVariable(c.local("k"), 0),
      setVariable(c.local("in"), 0),
      setVariable(c.local("r"), ""),
      setVariable(c.local("i"), 0),
      repeat(lengthOf(c.arg("text")), [
        changeVariable(c.local("i"), 1),
        ifElse(eq(letterOf(v3(c.local("i")), c.arg("text")), " "), [
          ifThen(and(eq(v3(c.local("in")), 1), eq(v3(c.local("k")), c.arg("n"))), [ret(v3(c.local("r")))]),
          setVariable(c.local("in"), 0)
        ], [
          ifThen(eq(v3(c.local("in")), 0), [changeVariable(c.local("k"), 1), setVariable(c.local("in"), 1)]),
          ifThen(eq(v3(c.local("k")), c.arg("n")), [setVariable(c.local("r"), join(v3(c.local("r")), letterOf(v3(c.local("i")), c.arg("text"))))])
        ])
      ]),
      ret(v3(c.local("r")))
    ]
  },
  between: {
    // the text after the first `start`, up to the next `end` ("" if either is missing)
    args: ["start", "end", "text"],
    locals: ["i", "rest", "j"],
    body: (c) => [
      setVariable(c.local("i"), callR(c.helper("indexof"), [c.arg("start"), c.arg("text")])),
      ifThen(eq(v3(c.local("i")), 0), [ret("")]),
      setVariable(c.local("rest"), callR(c.helper("letters"), [add(v3(c.local("i")), lengthOf(c.arg("start"))), lengthOf(c.arg("text")), c.arg("text")])),
      setVariable(c.local("j"), callR(c.helper("indexof"), [c.arg("end"), v3(c.local("rest"))])),
      ifThen(eq(v3(c.local("j")), 0), [ret("")]),
      ret(callR(c.helper("letters"), [1, sub(v3(c.local("j")), 1), v3(c.local("rest"))]))
    ]
  },
  // ---- Math+
  map: {
    // value from the range a..b to the same place in c..d
    args: ["x", "a", "b", "c", "d"],
    body: (c) => [
      ifThen(eq(c.arg("a"), c.arg("b")), [ret(c.arg("c"))]),
      ret(add(c.arg("c"), div(mul(sub(c.arg("x"), c.arg("a")), sub(c.arg("d"), c.arg("c"))), sub(c.arg("b"), c.arg("a")))))
    ]
  },
  wrap: {
    // into min..max, going round (like an angle): wrap 370 between 0 and 360 = 10
    args: ["x", "lo", "hi"],
    body: (c) => [
      ifThen(eq(c.arg("lo"), c.arg("hi")), [ret(c.arg("lo"))]),
      ret(add(c.arg("lo"), mod(sub(c.arg("x"), c.arg("lo")), sub(c.arg("hi"), c.arg("lo")))))
    ]
  },
  roundstep: {
    args: ["x", "step"],
    body: (c) => [
      ifThen(eq(c.arg("step"), 0), [ret(c.arg("x"))]),
      // steps like 0.1 or 0.05: divide by 10 or 20 (times 0.1 gives 0.7000000000000001)
      ifThen(eq(div(1, c.arg("step")), round(div(1, c.arg("step")))), [ret(div(round(div(c.arg("x"), c.arg("step"))), div(1, c.arg("step"))))]),
      ret(mul(round(div(c.arg("x"), c.arg("step"))), c.arg("step")))
    ]
  },
  factorial: {
    args: ["n"],
    locals: ["r", "i"],
    body: (c) => [
      ifThen(lt(c.arg("n"), 0), [ret(div(0, 0))]),
      // (past 170 it's Infinity anyway)
      ifThen(gt(round(c.arg("n")), 170), [ret(div(1, 0))]),
      setVariable(c.local("r"), 1),
      setVariable(c.local("i"), 0),
      repeat(round(c.arg("n")), [changeVariable(c.local("i"), 1), setVariable(c.local("r"), mul(v3(c.local("r")), v3(c.local("i"))))]),
      ret(v3(c.local("r")))
    ]
  },
  isprime: {
    args: ["n"],
    locals: ["d"],
    body: (c) => [
      ifThen(or(lt(c.arg("n"), 2), not(eq(c.arg("n"), round(c.arg("n"))))), [ret(FALSE)]),
      // (past 2^53 numbers aren't exact; and checking would take for ever)
      ifThen(not(lt(c.arg("n"), 2 ** 53)), [ret(FALSE)]),
      ifThen(lt(c.arg("n"), 4), [ret(TRUE)]),
      ifThen(eq(mod(c.arg("n"), 2), 0), [ret(FALSE)]),
      setVariable(c.local("d"), 3),
      repeatUntil(gt(mul(v3(c.local("d")), v3(c.local("d"))), c.arg("n")), [
        ifThen(eq(mod(c.arg("n"), v3(c.local("d"))), 0), [ret(FALSE)]),
        changeVariable(c.local("d"), 2)
      ]),
      ret(TRUE)
    ]
  },
  hash01: {
    // a number from 0 up to 1 that looks random but is always the same for the same seed
    args: ["seed"],
    locals: ["t"],
    body: (c) => [
      setVariable(c.local("t"), mul(mathop("sin", add(mul(c.arg("seed"), 12.9898), 78.233)), 43758.5453)),
      setVariable(c.local("t"), sub(v3(c.local("t")), mathop("floor", v3(c.local("t"))))),
      setVariable(c.local("t"), mul(mathop("sin", add(mul(v3(c.local("t")), 311.7), mul(c.arg("seed"), 0.1731))), 24634.6345)),
      ret(sub(v3(c.local("t")), mathop("floor", v3(c.local("t")))))
    ]
  },
  seedof: {
    // a seed as a number: a number stays itself; text becomes a number from its letters (so "apple" isn't seed 0).
    // Plain Scratch reads capitals as small letters here, so "Apple" is "apple" (the same in Nova projects)
    args: ["seed"],
    locals: ["h", "i", "k"],
    body: (c) => [
      ifThen(eq(mul(c.arg("seed"), 1), c.arg("seed")), [ret(c.arg("seed"))]),
      setVariable(c.local("h"), 7),
      setVariable(c.local("i"), 0),
      repeat(lengthOf(c.arg("seed")), [
        changeVariable(c.local("i"), 1),
        setVariable(c.local("k"), callR(c.helper("charcode"), [letterOf(v3(c.local("i")), c.arg("seed"))])),
        // (a letter not in the table: 63, like "?")
        ifThen(eq(lengthOf(v3(c.local("k"))), 0), [setVariable(c.local("k"), 63)]),
        setVariable(c.local("h"), mod(add(mul(v3(c.local("h")), 31), v3(c.local("k"))), 1000003))
      ]),
      ret(v3(c.local("h")))
    ]
  },
  seeded: {
    // like pick random, but the same seed gives the same answer. Whole numbers unless either end is written with a
    // decimal point, like Scratch's own: "0.0 to 1" gives decimals (checking the value said 0.0 was whole)
    args: ["a", "b", "seed"],
    locals: ["h"],
    body: (c) => [
      setVariable(c.local("h"), callR(c.helper("hash01"), [callR(c.helper("seedof"), [c.arg("seed")])])),
      ifThen(and(not(contains(c.arg("a"), ".")), not(contains(c.arg("b"), "."))), [
        ifThen(gt(c.arg("a"), c.arg("b")), [ret(add(c.arg("b"), mathop("floor", mul(v3(c.local("h")), add(sub(c.arg("a"), c.arg("b")), 1)))))]),
        ret(add(c.arg("a"), mathop("floor", mul(v3(c.local("h")), add(sub(c.arg("b"), c.arg("a")), 1)))))
      ]),
      ret(add(c.arg("a"), mul(v3(c.local("h")), sub(c.arg("b"), c.arg("a")))))
    ]
  },
  noise: {
    // smooth noise from 0 to 1: close x values give close answers
    args: ["x"],
    locals: ["i", "f", "u", "p", "q"],
    body: (c) => [
      setVariable(c.local("i"), mathop("floor", c.arg("x"))),
      setVariable(c.local("f"), sub(c.arg("x"), v3(c.local("i")))),
      setVariable(c.local("u"), mul(mul(v3(c.local("f")), v3(c.local("f"))), sub(3, mul(2, v3(c.local("f")))))),
      setVariable(c.local("p"), callR(c.helper("hash01"), [v3(c.local("i"))])),
      setVariable(c.local("q"), callR(c.helper("hash01"), [add(v3(c.local("i")), 1)])),
      ret(add(v3(c.local("p")), mul(sub(v3(c.local("q")), v3(c.local("p"))), v3(c.local("u")))))
    ]
  }
});
var CHAR_CODES = (() => {
  const out2 = [9, 10, 11, 12, 13];
  const range = (a, b, skip = []) => {
    for (let c = a; c <= b; c++) if (!skip.includes(c)) out2.push(c);
  };
  range(32, 64);
  range(97, 122);
  range(65, 90);
  range(91, 96);
  range(123, 126);
  range(160, 191);
  range(223, 255, [247]);
  range(192, 222, [215]);
  out2.push(215, 247);
  return out2;
})();
var CHARS = CHAR_CODES.map((c) => String.fromCharCode(c));
var CODES = CHAR_CODES.map(String);
var DIGITS36 = "0123456789abcdefghijklmnopqrstuvwxyz";
var B64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
var URL_SAFE = [..."abcdefghijklmnopqrstuvwxyz0123456789-_.~"];
var POW2 = ["1", "2", "4", "8", "16", "32", "64", "128"];
var listField3 = (l) => ({ LIST: { value: l.name, id: l.id } });
var clearList2 = (l) => block("data_deletealloflist", {}, listField3(l));
var pushList2 = (l, x) => block("data_addtolist", { ITEM: valueInput(x) }, listField3(l));
var lenList2 = (l) => block("data_lengthoflist", {}, listField3(l));
var eachLetter = (c, each) => [
  setVariable(c.local("r"), ""),
  setVariable(c.local("i"), 0),
  repeat(lengthOf(c.arg("text")), [
    changeVariable(c.local("i"), 1),
    setVariable(c.local("ch"), letterOf(v3(c.local("i")), c.arg("text"))),
    ...each(() => v3(c.local("ch")))
  ]),
  ret(v3(c.local("r")))
];
var appendTo = (c, x) => setVariable(c.local("r"), join(v3(c.local("r")), x));
Object.assign(HELPERS, {
  charcode: {
    // a character's code from the table ('' if it isn't there)
    args: ["c"],
    locals: ["k"],
    lists: { chars: CHARS, codes: CODES },
    body: (c) => [
      ifThen(eq(lengthOf(c.arg("c")), 0), [ret("")]),
      setVariable(c.local("k"), itemNumOf(c.list("chars"), c.arg("c"))),
      ifThen(eq(v3(c.local("k")), 0), [ret("")]),
      ret(itemOf(c.list("codes"), v3(c.local("k"))))
    ]
  },
  unicode: { args: ["text"], body: (c) => [ret(callR(c.helper("charcode"), [letterOf(1, c.arg("text"))]))] },
  fromunicode: {
    args: ["n"],
    locals: ["k"],
    lists: { chars: CHARS, codes: CODES },
    body: (c) => [
      ifThen(eq(lengthOf(c.arg("n")), 0), [ret("")]),
      setVariable(c.local("k"), itemNumOf(c.list("codes"), c.arg("n"))),
      ifThen(eq(v3(c.local("k")), 0), [ret("")]),
      ret(itemOf(c.list("chars"), v3(c.local("k"))))
    ]
  },
  bytesof: {
    // the text's UTF-8 bytes into the bytes list (a character not in the table: "?"); gives how many
    args: ["text"],
    locals: ["i", "c"],
    lists: { bytes: [] },
    body: (c) => [
      clearList2(c.list("bytes")),
      setVariable(c.local("i"), 0),
      repeat(lengthOf(c.arg("text")), [
        changeVariable(c.local("i"), 1),
        setVariable(c.local("c"), callR(c.helper("charcode"), [letterOf(v3(c.local("i")), c.arg("text"))])),
        ifThen(eq(lengthOf(v3(c.local("c"))), 0), [setVariable(c.local("c"), 63)]),
        ifElse(lt(v3(c.local("c")), 128), [pushList2(c.list("bytes"), v3(c.local("c")))], [
          pushList2(c.list("bytes"), add(192, mathop("floor", div(v3(c.local("c")), 64)))),
          pushList2(c.list("bytes"), add(128, mod(v3(c.local("c")), 64)))
        ])
      ]),
      ret(lenList2(c.list("bytes")))
    ]
  },
  bytestext: {
    // the bytes list (UTF-8) back into text ("?" for a character not in the table)
    args: [],
    locals: ["i", "b", "r", "ch"],
    lists: { bytes: [] },
    body: (c) => {
      const out2 = (code) => [
        setVariable(c.local("ch"), callR(c.helper("fromunicode"), [code])),
        ifThen(eq(lengthOf(v3(c.local("ch"))), 0), [setVariable(c.local("ch"), "?")]),
        appendTo(c, v3(c.local("ch")))
      ];
      const byteAt = (k) => itemOf(c.list("bytes"), k);
      return [
        setVariable(c.local("r"), ""),
        setVariable(c.local("i"), 1),
        repeatUntil(gt(v3(c.local("i")), lenList2(c.list("bytes"))), [
          setVariable(c.local("b"), byteAt(v3(c.local("i")))),
          ifElse(lt(v3(c.local("b")), 128), [...out2(v3(c.local("b"))), changeVariable(c.local("i"), 1)], [
            ifElse(lt(v3(c.local("b")), 224), [
              ...out2(add(mul(sub(v3(c.local("b")), 192), 64), sub(byteAt(add(v3(c.local("i")), 1)), 128))),
              changeVariable(c.local("i"), 2)
            ], [
              // (3 and 4 byte characters aren't in the table)
              appendTo(c, "?"),
              ifElse(lt(v3(c.local("b")), 240), [changeVariable(c.local("i"), 3)], [changeVariable(c.local("i"), 4)])
            ])
          ])
        ]),
        ret(v3(c.local("r")))
      ];
    }
  },
  hexbyte: {
    args: ["b"],
    body: (c) => [ret(join(letterOf(add(mathop("floor", div(c.arg("b"), 16)), 1), "0123456789abcdef"), letterOf(add(mod(c.arg("b"), 16), 1), "0123456789abcdef")))]
  },
  hexbyteup: {
    args: ["b"],
    body: (c) => [ret(join(letterOf(add(mathop("floor", div(c.arg("b"), 16)), 1), "0123456789ABCDEF"), letterOf(add(mod(c.arg("b"), 16), 1), "0123456789ABCDEF")))]
  },
  hexval: {
    // a hex digit's value, either case (-1 if it isn't one)
    args: ["d"],
    locals: ["k"],
    lists: { digits36: [...DIGITS36] },
    body: (c) => [
      ifThen(not(eq(lengthOf(c.arg("d")), 1)), [ret(-1)]),
      setVariable(c.local("k"), itemNumOf(c.list("digits36"), c.arg("d"))),
      ifThen(or(eq(v3(c.local("k")), 0), gt(v3(c.local("k")), 16)), [ret(-1)]),
      ret(sub(v3(c.local("k")), 1))
    ]
  },
  encodehex: {
    args: ["text"],
    locals: ["n", "i", "r"],
    lists: { bytes: [] },
    body: (c) => [
      setVariable(c.local("n"), callR(c.helper("bytesof"), [c.arg("text")])),
      setVariable(c.local("r"), ""),
      setVariable(c.local("i"), 0),
      repeat(v3(c.local("n")), [
        changeVariable(c.local("i"), 1),
        appendTo(c, callR(c.helper("hexbyte"), [itemOf(c.list("bytes"), v3(c.local("i")))]))
      ]),
      ret(v3(c.local("r")))
    ]
  },
  encodebase64: {
    args: ["text"],
    locals: ["n", "i", "r", "b1", "b2", "b3"],
    lists: { bytes: [] },
    body: (c) => {
      const L = (x) => letterOf(add(x, 1), B64);
      const b = (k) => v3(c.local(`b${k}`));
      const byteAt = (k) => itemOf(c.list("bytes"), k);
      return [
        setVariable(c.local("n"), callR(c.helper("bytesof"), [c.arg("text")])),
        setVariable(c.local("r"), ""),
        setVariable(c.local("i"), 1),
        repeatUntil(gt(v3(c.local("i")), v3(c.local("n"))), [
          // (past the end an item is "", which counts as 0)
          setVariable(c.local("b1"), byteAt(v3(c.local("i")))),
          setVariable(c.local("b2"), add(0, byteAt(add(v3(c.local("i")), 1)))),
          setVariable(c.local("b3"), add(0, byteAt(add(v3(c.local("i")), 2)))),
          appendTo(c, join(L(mathop("floor", div(b(1), 4))), L(add(mul(mod(b(1), 4), 16), mathop("floor", div(b(2), 16)))))),
          ifElse(gt(add(v3(c.local("i")), 1), v3(c.local("n"))), [appendTo(c, "==")], [
            appendTo(c, L(add(mul(mod(b(2), 16), 4), mathop("floor", div(b(3), 64))))),
            ifElse(gt(add(v3(c.local("i")), 2), v3(c.local("n"))), [appendTo(c, "=")], [appendTo(c, L(mod(b(3), 64)))])
          ]),
          changeVariable(c.local("i"), 3)
        ]),
        ret(v3(c.local("r")))
      ];
    }
  },
  encodeurl: {
    // letters, digits and - _ . ~ stay; everything else becomes %XX (UTF-8)
    args: ["text"],
    locals: ["i", "r", "ch", "c"],
    lists: { urlsafe: URL_SAFE },
    body: (c) => eachLetter(c, (ch) => [
      ifElse(gt(itemNumOf(c.list("urlsafe"), ch()), 0), [appendTo(c, ch())], [
        setVariable(c.local("c"), callR(c.helper("charcode"), [ch()])),
        ifThen(eq(lengthOf(v3(c.local("c"))), 0), [setVariable(c.local("c"), 63)]),
        ifElse(lt(v3(c.local("c")), 128), [appendTo(c, join("%", callR(c.helper("hexbyteup"), [v3(c.local("c"))])))], [
          appendTo(c, join("%", callR(c.helper("hexbyteup"), [add(192, mathop("floor", div(v3(c.local("c")), 64)))]))),
          appendTo(c, join("%", callR(c.helper("hexbyteup"), [add(128, mod(v3(c.local("c")), 64))])))
        ])
      ])
    ])
  },
  decodehex: {
    args: ["text"],
    locals: ["i", "h", "l"],
    lists: { bytes: [] },
    body: (c) => [
      clearList2(c.list("bytes")),
      setVariable(c.local("i"), 1),
      repeatUntil(gt(v3(c.local("i")), lengthOf(c.arg("text"))), [
        setVariable(c.local("h"), callR(c.helper("hexval"), [letterOf(v3(c.local("i")), c.arg("text"))])),
        setVariable(c.local("l"), callR(c.helper("hexval"), [letterOf(add(v3(c.local("i")), 1), c.arg("text"))])),
        ifThen(and(not(lt(v3(c.local("h")), 0)), not(lt(v3(c.local("l")), 0))), [pushList2(c.list("bytes"), add(mul(v3(c.local("h")), 16), v3(c.local("l"))))]),
        changeVariable(c.local("i"), 2)
      ]),
      ret(callR(c.helper("bytestext"), []))
    ]
  },
  decodebase64: {
    // (plain Scratch can't tell "A" from "a", so this is only right in Nova projects)
    args: ["text"],
    locals: ["i", "d", "acc", "bits", "p"],
    lists: { bytes: [], b64: [...B64], pow2: POW2 },
    body: (c) => [
      clearList2(c.list("bytes")),
      setVariable(c.local("acc"), 0),
      setVariable(c.local("bits"), 0),
      setVariable(c.local("i"), 0),
      repeat(lengthOf(c.arg("text")), [
        changeVariable(c.local("i"), 1),
        setVariable(c.local("d"), sub(itemNumOf(c.list("b64"), letterOf(v3(c.local("i")), c.arg("text"))), 1)),
        ifThen(not(lt(v3(c.local("d")), 0)), [
          setVariable(c.local("acc"), add(mul(v3(c.local("acc")), 64), v3(c.local("d")))),
          changeVariable(c.local("bits"), 6),
          ifThen(not(lt(v3(c.local("bits")), 8)), [
            changeVariable(c.local("bits"), -8),
            setVariable(c.local("p"), itemOf(c.list("pow2"), add(v3(c.local("bits")), 1))),
            pushList2(c.list("bytes"), mathop("floor", div(v3(c.local("acc")), v3(c.local("p"))))),
            setVariable(c.local("acc"), mod(v3(c.local("acc")), v3(c.local("p"))))
          ])
        ])
      ]),
      ret(callR(c.helper("bytestext"), []))
    ]
  },
  decodeurl: {
    args: ["text"],
    locals: ["i", "r", "ch", "h", "l", "b", "lead"],
    body: (c) => {
      const fromCode = (x) => callR(c.helper("fromunicode"), [x]);
      return [
        setVariable(c.local("r"), ""),
        setVariable(c.local("lead"), 0),
        setVariable(c.local("i"), 1),
        repeatUntil(gt(v3(c.local("i")), lengthOf(c.arg("text"))), [
          setVariable(c.local("ch"), letterOf(v3(c.local("i")), c.arg("text"))),
          setVariable(c.local("h"), callR(c.helper("hexval"), [letterOf(add(v3(c.local("i")), 1), c.arg("text"))])),
          setVariable(c.local("l"), callR(c.helper("hexval"), [letterOf(add(v3(c.local("i")), 2), c.arg("text"))])),
          ifElse(and(eq(v3(c.local("ch")), "%"), and(not(lt(v3(c.local("h")), 0)), not(lt(v3(c.local("l")), 0)))), [
            setVariable(c.local("b"), add(mul(v3(c.local("h")), 16), v3(c.local("l")))),
            changeVariable(c.local("i"), 3),
            ifElse(lt(v3(c.local("b")), 128), [appendTo(c, fromCode(v3(c.local("b"))))], [
              ifElse(not(lt(v3(c.local("b")), 192)), [setVariable(c.local("lead"), v3(c.local("b")))], [
                ifThen(gt(v3(c.local("lead")), 0), [
                  appendTo(c, fromCode(add(mul(sub(v3(c.local("lead")), 192), 64), sub(v3(c.local("b")), 128)))),
                  setVariable(c.local("lead"), 0)
                ])
              ])
            ])
          ], [appendTo(c, v3(c.local("ch"))), changeVariable(c.local("i"), 1)])
        ]),
        ret(v3(c.local("r")))
      ];
    }
  },
  tonumbers: {
    // each character as 3 digits (its code; "063" for one not in the table): for cloud variables
    args: ["text"],
    locals: ["i", "r", "ch", "c"],
    body: (c) => eachLetter(c, (ch) => [
      setVariable(c.local("c"), callR(c.helper("charcode"), [ch()])),
      ifThen(eq(lengthOf(v3(c.local("c"))), 0), [setVariable(c.local("c"), 63)]),
      ifThen(lt(v3(c.local("c")), 10), [setVariable(c.local("c"), join("0", v3(c.local("c"))))]),
      ifThen(lt(v3(c.local("c")), 100), [setVariable(c.local("c"), join("0", v3(c.local("c"))))]),
      appendTo(c, v3(c.local("c")))
    ])
  },
  fromnumbers: {
    args: ["text"],
    locals: ["i", "r"],
    body: (c) => [
      setVariable(c.local("r"), ""),
      setVariable(c.local("i"), 1),
      repeatUntil(gt(add(v3(c.local("i")), 2), lengthOf(c.arg("text"))), [
        appendTo(c, callR(c.helper("fromunicode"), [
          join(join(letterOf(v3(c.local("i")), c.arg("text")), letterOf(add(v3(c.local("i")), 1), c.arg("text"))), letterOf(add(v3(c.local("i")), 2), c.arg("text")))
        ])),
        changeVariable(c.local("i"), 3)
      ]),
      ret(v3(c.local("r")))
    ]
  },
  // ---- number formats
  pick: { args: ["c", "a", "b"], body: (c) => [ifThen(eq(c.arg("c"), TRUE), [ret(c.arg("a"))]), ret(c.arg("b"))] },
  formatk: {
    // 1.2K, 3.4M, 5B, 6T (one decimal); under 1000 as it is (2 decimals at most)
    args: ["n"],
    locals: ["a"],
    body: (c) => {
      const scaled = (by, suffix) => ret(join(div(round(mul(div(c.arg("n"), by), 10)), 10), suffix));
      return [
        setVariable(c.local("a"), mathop("abs", c.arg("n"))),
        // (the next unit up from where rounding would give 1000: 999950 is 1M, not 1000K)
        ifThen(not(lt(v3(c.local("a")), 99995e7)), [scaled(1e12, "T")]),
        ifThen(not(lt(v3(c.local("a")), 99995e4)), [scaled(1e9, "B")]),
        ifThen(not(lt(v3(c.local("a")), 999950)), [scaled(1e6, "M")]),
        ifThen(not(lt(v3(c.local("a")), 999.995)), [scaled(1e3, "K")]),
        ret(div(round(mul(c.arg("n"), 100)), 100))
      ];
    }
  },
  formatcommas: {
    // 1234567.5 → 1,234,567.5
    args: ["n"],
    locals: ["t", "sign", "p", "int", "frac", "r", "i", "k"],
    body: (c) => [
      setVariable(c.local("t"), join("", c.arg("n"))),
      // (written with an exponent, like 1e+21: as it is)
      ifThen(gt(callR(c.helper("indexof"), ["e", v3(c.local("t"))]), 0), [ret(v3(c.local("t")))]),
      setVariable(c.local("sign"), ""),
      ifThen(eq(letterOf(1, v3(c.local("t"))), "-"), [
        setVariable(c.local("sign"), "-"),
        setVariable(c.local("t"), callR(c.helper("letters"), [2, lengthOf(v3(c.local("t"))), v3(c.local("t"))]))
      ]),
      setVariable(c.local("p"), callR(c.helper("indexof"), [".", v3(c.local("t"))])),
      ifElse(gt(v3(c.local("p")), 0), [
        setVariable(c.local("int"), callR(c.helper("letters"), [1, sub(v3(c.local("p")), 1), v3(c.local("t"))])),
        setVariable(c.local("frac"), callR(c.helper("letters"), [v3(c.local("p")), lengthOf(v3(c.local("t"))), v3(c.local("t"))]))
      ], [setVariable(c.local("int"), v3(c.local("t"))), setVariable(c.local("frac"), "")]),
      setVariable(c.local("r"), ""),
      setVariable(c.local("k"), 0),
      setVariable(c.local("i"), lengthOf(v3(c.local("int")))),
      repeat(lengthOf(v3(c.local("int"))), [
        setVariable(c.local("r"), join(letterOf(v3(c.local("i")), v3(c.local("int"))), v3(c.local("r")))),
        changeVariable(c.local("k"), 1),
        ifThen(and(eq(mod(v3(c.local("k")), 3), 0), gt(v3(c.local("i")), 1)), [setVariable(c.local("r"), join(",", v3(c.local("r"))))]),
        changeVariable(c.local("i"), -1)
      ]),
      ret(join(join(v3(c.local("sign")), v3(c.local("r"))), v3(c.local("frac"))))
    ]
  },
  formatfixed: {
    // always 2 decimals: 3.1 → 3.10
    args: ["n"],
    locals: ["r", "a", "d"],
    body: (c) => [
      setVariable(c.local("r"), round(mul(c.arg("n"), 100))),
      setVariable(c.local("a"), mathop("abs", v3(c.local("r")))),
      setVariable(c.local("d"), mod(v3(c.local("a")), 100)),
      ifThen(lt(v3(c.local("d")), 10), [setVariable(c.local("d"), join("0", v3(c.local("d"))))]),
      ret(join(join(join(callR(c.helper("pick"), [lt(v3(c.local("r")), 0), "-", ""]), mathop("floor", div(v3(c.local("a")), 100))), "."), v3(c.local("d"))))
    ]
  },
  formatsci: {
    // 12345 → 1.23e+4 (like JavaScript's toExponential(2))
    args: ["n"],
    locals: ["e", "m"],
    body: (c) => [
      // (text that isn't a number is 0; Infinity as it is)
      ifThen(eq(mul(c.arg("n"), 1), 0), [ret("0.00e+0")]),
      ifThen(not(finite(c.arg("n"))), [ret(c.arg("n"))]),
      setVariable(c.local("e"), mathop("floor", mathop("log", mathop("abs", c.arg("n"))))),
      setVariable(c.local("m"), div(round(mul(div(c.arg("n"), mathop("10 ^", v3(c.local("e")))), 100)), 100)),
      ifThen(not(lt(mathop("abs", v3(c.local("m"))), 10)), [setVariable(c.local("m"), div(v3(c.local("m")), 10)), changeVariable(c.local("e"), 1)]),
      ifThen(lt(mathop("abs", v3(c.local("m"))), 1), [setVariable(c.local("m"), mul(v3(c.local("m")), 10)), changeVariable(c.local("e"), -1)]),
      ret(join(join(callR(c.helper("formatfixed"), [v3(c.local("m"))]), "e"), callR(c.helper("pick"), [lt(v3(c.local("e")), 0), v3(c.local("e")), join("+", v3(c.local("e")))])))
    ]
  },
  // ---- case styles
  titlecase: {
    args: ["text"],
    locals: ["i", "r", "ch", "start"],
    body: (c) => [
      setVariable(c.local("start"), 1),
      ...eachLetter(c, (ch) => [
        ifElse(eq(ch(), " "), [appendTo(c, " "), setVariable(c.local("start"), 1)], [
          ifElse(eq(v3(c.local("start")), 1), [appendTo(c, callR(c.helper("upper"), [ch()]))], [appendTo(c, callR(c.helper("lower"), [ch()]))]),
          setVariable(c.local("start"), 0)
        ])
      ])
    ]
  },
  sentencecase: {
    // small letters, with a capital to start each sentence (after . ! or ?)
    args: ["text"],
    locals: ["i", "r", "ch", "cap"],
    lists: { lower: [..."abcdefghijklmnopqrstuvwxyz"] },
    body: (c) => [
      setVariable(c.local("cap"), 1),
      ...eachLetter(c, (ch) => [
        ifElse(and(eq(v3(c.local("cap")), 1), gt(itemNumOf(c.list("lower"), ch()), 0)), [
          appendTo(c, callR(c.helper("upper"), [ch()])),
          setVariable(c.local("cap"), 0)
        ], [appendTo(c, callR(c.helper("lower"), [ch()]))]),
        ifThen(or(eq(ch(), "."), or(eq(ch(), "!"), eq(ch(), "?"))), [setVariable(c.local("cap"), 1)])
      ])
    ]
  },
  wordcase: {
    // words (split at spaces, _ and -) joined: mode 1 camelCase, 2 snake_case, 3 kebab-case
    args: ["text", "mode"],
    locals: ["i", "r", "ch", "fresh", "words"],
    body: (c) => [
      setVariable(c.local("fresh"), 1),
      setVariable(c.local("words"), 0),
      ...eachLetter(c, (ch) => [
        ifElse(or(eq(ch(), " "), or(eq(ch(), "_"), eq(ch(), "-"))), [setVariable(c.local("fresh"), 1)], [
          ifElse(and(eq(v3(c.local("fresh")), 1), gt(v3(c.local("words")), 0)), [
            ifElse(
              eq(c.arg("mode"), 1),
              [appendTo(c, callR(c.helper("upper"), [ch()]))],
              [appendTo(c, join(callR(c.helper("pick"), [eq(c.arg("mode"), 2), "_", "-"]), callR(c.helper("lower"), [ch()])))]
            )
          ], [appendTo(c, callR(c.helper("lower"), [ch()]))]),
          setVariable(c.local("fresh"), 0),
          setVariable(c.local("words"), 1)
        ])
      ])
    ]
  },
  // ---- Math+
  nroot: {
    // the n-th root of x (odd roots of negatives too; whole answers come out exact)
    args: ["n", "x"],
    locals: ["r", "k"],
    body: (c) => [
      ifThen(eq(c.arg("n"), 0), [ret(div(0, 0))]),
      ifThen(and(lt(c.arg("x"), 0), not(eq(mod(c.arg("n"), 2), 1))), [ret(div(0, 0))]),
      // (square roots: Scratch's own √, the most exact)
      ifThen(eq(c.arg("n"), 2), [ret(mathop("sqrt", c.arg("x")))]),
      setVariable(c.local("r"), mathop("e ^", div(mathop("ln", mathop("abs", c.arg("x"))), c.arg("n")))),
      setVariable(c.local("k"), round(v3(c.local("r")))),
      ifThen(eq(callR(c.helper("pow"), [v3(c.local("k")), c.arg("n")]), mathop("abs", c.arg("x"))), [setVariable(c.local("r"), v3(c.local("k")))]),
      ifThen(lt(c.arg("x"), 0), [ret(sub(0, v3(c.local("r"))))]),
      ret(v3(c.local("r")))
    ]
  },
  logbase: {
    // log of x to a base (within a hair of a whole number: that whole number, so log 1000 base 10 = 3)
    args: ["b", "x"],
    locals: ["r"],
    body: (c) => [
      setVariable(c.local("r"), div(mathop("ln", c.arg("x")), mathop("ln", c.arg("b")))),
      ifThen(lt(mathop("abs", sub(v3(c.local("r")), round(v3(c.local("r"))))), 1e-9), [ret(round(v3(c.local("r"))))]),
      ret(v3(c.local("r")))
    ]
  },
  trunc: { args: ["x"], body: (c) => [ifThen(lt(c.arg("x"), 0), [ret(mathop("ceiling", c.arg("x")))]), ret(mathop("floor", c.arg("x")))] },
  isint: {
    args: ["x"],
    body: (c) => [
      ifThen(eq(callR(c.helper("isnumber"), [c.arg("x")]), FALSE), [ret(FALSE)]),
      ifThen(eq(c.arg("x"), round(c.arg("x"))), [ret(TRUE)]),
      ret(FALSE)
    ]
  },
  tobase: {
    // a whole number written in one base (2–36), written in another ('' if it isn't one)
    args: ["n", "from", "to"],
    locals: ["t", "neg", "i", "d", "x", "r"],
    lists: { digits36: [...DIGITS36] },
    body: (c) => [
      ifThen(or(or(lt(c.arg("from"), 2), gt(c.arg("from"), 36)), or(lt(c.arg("to"), 2), gt(c.arg("to"), 36))), [ret("")]),
      setVariable(c.local("t"), join("", c.arg("n"))),
      setVariable(c.local("neg"), 0),
      ifThen(eq(letterOf(1, v3(c.local("t"))), "-"), [
        setVariable(c.local("neg"), 1),
        setVariable(c.local("t"), callR(c.helper("letters"), [2, lengthOf(v3(c.local("t"))), v3(c.local("t"))]))
      ]),
      ifThen(eq(lengthOf(v3(c.local("t"))), 0), [ret("")]),
      setVariable(c.local("x"), 0),
      setVariable(c.local("i"), 0),
      repeat(lengthOf(v3(c.local("t"))), [
        changeVariable(c.local("i"), 1),
        setVariable(c.local("d"), sub(itemNumOf(c.list("digits36"), letterOf(v3(c.local("i")), v3(c.local("t")))), 1)),
        ifThen(or(lt(v3(c.local("d")), 0), not(lt(v3(c.local("d")), c.arg("from")))), [ret("")]),
        setVariable(c.local("x"), add(mul(v3(c.local("x")), c.arg("from")), v3(c.local("d"))))
      ]),
      ifThen(eq(v3(c.local("x")), 0), [ret("0")]),
      // (too big: Infinity, and the loop would never end)
      ifThen(not(finite(v3(c.local("x")))), [ret("")]),
      setVariable(c.local("r"), ""),
      repeatUntil(eq(v3(c.local("x")), 0), [
        setVariable(c.local("r"), join(letterOf(add(mod(v3(c.local("x")), c.arg("to")), 1), DIGITS36), v3(c.local("r")))),
        setVariable(c.local("x"), mathop("floor", div(v3(c.local("x")), c.arg("to"))))
      ]),
      ifThen(eq(v3(c.local("neg")), 1), [ret(join("-", v3(c.local("r"))))]),
      ret(v3(c.local("r")))
    ]
  },
  tobinary: {
    // a whole number in binary (a negative one with a minus sign)
    args: ["n"],
    body: (c) => [ret(callR(c.helper("tobase"), [callR(c.helper("trunc"), [c.arg("n")]), 10, 2]))]
  },
  frombinary: {
    args: ["t"],
    locals: ["r"],
    body: (c) => [
      setVariable(c.local("r"), callR(c.helper("tobase"), [c.arg("t"), 2, 10])),
      ifThen(eq(lengthOf(v3(c.local("r"))), 0), [ret(0)]),
      ret(add(v3(c.local("r")), 0))
    ]
  },
  // ---- more bits (32-bit, like JavaScript)
  ushr: {
    // a >>> n: shifted right with zeros coming in (0 and up)
    args: ["a", "n"],
    body: (c) => [ret(mathop("floor", div(mod(callR(c.helper("int32"), [c.arg("a")]), TWO32), callR(c.helper("pow"), [2, mod(callR(c.helper("int32"), [c.arg("n")]), 32)]))))]
  },
  rotl: {
    // the bits turned to the left (the ones falling off the top come back at the bottom)
    args: ["a", "n"],
    locals: ["x", "s", "lo"],
    body: (c) => [
      setVariable(c.local("x"), mod(callR(c.helper("int32"), [c.arg("a")]), TWO32)),
      setVariable(c.local("s"), mod(callR(c.helper("int32"), [c.arg("n")]), 32)),
      setVariable(c.local("lo"), callR(c.helper("pow"), [2, sub(32, v3(c.local("s")))])),
      ret(callR(c.helper("int32"), [add(
        mul(mod(v3(c.local("x")), v3(c.local("lo"))), callR(c.helper("pow"), [2, v3(c.local("s"))])),
        mathop("floor", div(v3(c.local("x")), v3(c.local("lo"))))
      )]))
    ]
  },
  rotr: {
    args: ["a", "n"],
    body: (c) => [ret(callR(c.helper("rotl"), [c.arg("a"), sub(32, mod(callR(c.helper("int32"), [c.arg("n")]), 32))]))]
  }
});
var NOISE_PRIME = 1048573;
var NOISE_MUL = 648027;
var NOISE_ADD = 395213;
var NOISE_ADD2 = 791401;
var NOISE_SCALE = 0.7071;
function noiseHelper(dims) {
  const axes = dims === 2 ? ["x", "y"] : ["x", "y", "z"];
  return {
    args: [...axes, "seed"],
    body: (c) => {
      const L = (n) => v3(c.local(n));
      const set = (n, e) => setVariable(c.local(n), e);
      const out2 = [];
      const hash = (into, n) => out2.push(
        set("q", mod(n, NOISE_PRIME)),
        set(into, mod(add(mul(mod(add(mul(L("q"), NOISE_MUL), NOISE_ADD), NOISE_PRIME), L("q")), NOISE_ADD2), NOISE_PRIME))
      );
      const fade2 = (t) => mul(mul(mul(t, t), t), add(mul(t, sub(mul(t, 6), 15)), 10));
      hash("hs", c.arg("seed"));
      for (const a of axes) {
        out2.push(set(`i${a}`, mathop("floor", c.arg(a))), set(`f${a}`, sub(c.arg(a), L(`i${a}`))));
      }
      hash("h0", add(L("ix"), L("hs")));
      hash("h1", add(add(L("ix"), 1), L("hs")));
      for (const p of ["0", "1"]) {
        hash(`h${p}0`, add(L(`h${p}`), L("iy")));
        hash(`h${p}1`, add(add(L(`h${p}`), L("iy")), 1));
      }
      if (dims === 3) {
        for (const p of ["00", "01", "10", "11"]) {
          hash(`h${p}0`, add(L(`h${p}`), L("iz")));
          hash(`h${p}1`, add(add(L(`h${p}`), L("iz")), 1));
        }
      }
      const corners = dims === 2 ? ["00", "01", "10", "11"] : ["000", "001", "010", "011", "100", "101", "110", "111"];
      for (const k of corners) {
        const h = L(`h${k}`);
        const d = (i) => k[i] === "0" ? L(`f${axes[i]}`) : sub(L(`f${axes[i]}`), 1);
        out2.push(
          set("t", sub(div(mod(h, 1024), 512), 1)),
          set("s", mul(L("t"), add(0.7854, mul(0.2146, mul(L("t"), L("t")))))),
          set("s2", mul(L("s"), L("s")))
        );
        const flat = div(add(mul(sub(1, L("s2")), d(0)), mul(mul(2, L("s")), d(1))), add(1, L("s2")));
        if (dims === 2) {
          out2.push(set(`n${k}`, mul(flat, sub(1, mul(2, mathop("floor", div(h, 524288)))))));
        } else {
          out2.push(
            set("b", mod(h, 2048)),
            set("z", sub(div(sub(h, L("b")), 524288), 1)),
            set(`n${k}`, add(
              mul(mul(flat, sub(1, mul(2, mathop("floor", div(L("b"), 1024))))), mathop("sqrt", sub(1, mul(L("z"), L("z"))))),
              mul(L("z"), d(2))
            ))
          );
        }
      }
      for (const a of axes) out2.push(set(`u${a}`, fade2(L(`f${a}`))));
      const mix = (p, q, t) => add(p, mul(sub(q, p), t));
      const level = (keys2, axis, prefix) => {
        const next = [];
        for (let i = 0; i < keys2.length; i += 2) {
          const name = `${prefix}${i / 2}`;
          out2.push(set(name, mix(L(keys2[i]), L(keys2[i + 1]), L(`u${axis}`))));
          next.push(name);
        }
        return next;
      };
      let keys = corners.map((k) => `n${k}`);
      for (const a of [...axes].reverse()) keys = level(keys, a, `m${a}`);
      out2.push(
        set("r", add(mul(L(keys[0]), NOISE_SCALE), 0.5)),
        ifThen(lt(L("r"), 0), [ret(0)]),
        ifThen(gt(L("r"), 1), [ret(1)]),
        ret(L("r"))
      );
      return out2;
    }
  };
}
function fractalHelper(dims) {
  const axes = dims === 2 ? ["x", "y"] : ["x", "y", "z"];
  const shift = { x: 0.31, y: 0.47, z: 0.19 };
  return {
    args: [...axes, "seed", "layers", "rough", "zoom"],
    locals: ["n", "r", "zm", "total", "norm", "amp", "m", "k"],
    body: (c) => {
      const L = (n) => v3(c.local(n));
      const set = (n, e) => setVariable(c.local(n), e);
      return [
        set("n", round(c.arg("layers"))),
        ifThen(lt(L("n"), 1), [set("n", 1)]),
        ifThen(gt(L("n"), 8), [set("n", 8)]),
        set("r", mul(c.arg("rough"), 1)),
        ifThen(lt(L("r"), 0), [set("r", 0)]),
        set("zm", mul(c.arg("zoom"), 1)),
        ifThen(eq(L("zm"), 0), [set("zm", 1)]),
        set("total", 0),
        set("norm", 0),
        set("amp", 1),
        set("m", 1),
        set("k", 0),
        repeat(L("n"), [
          // (layer 0 is exactly the quick block at x / zoom: × 1, + 0 change nothing)
          changeVariable(c.local("total"), mul(callR(c.helper(`noise${dims}`), [
            ...axes.map((a) => add(mul(div(c.arg(a), L("zm")), L("m")), mul(L("k"), shift[a]))),
            add(c.arg("seed"), L("k"))
          ]), L("amp"))),
          changeVariable(c.local("norm"), L("amp")),
          set("amp", mul(L("amp"), L("r"))),
          set("m", mul(L("m"), 2)),
          changeVariable(c.local("k"), 1)
        ]),
        set("r", div(L("total"), L("norm"))),
        ifThen(lt(L("r"), 0), [ret(0)]),
        ifThen(gt(L("r"), 1), [ret(1)]),
        ret(L("r"))
      ];
    }
  };
}
Object.assign(HELPERS, { noise2: noiseHelper(2), noise3: noiseHelper(3), fbm2: fractalHelper(2), fbm3: fractalHelper(3) });
Object.assign(HELPERS, CRYPTO_HELPERS);
Object.assign(HELPERS, AES_HELPERS);
HELPERS.bounceout = {
  args: ["x"],
  locals: ["x"],
  body: (c) => {
    const x = () => v3(c.local("x"));
    const piece = (shift, add0) => [
      setVariable(c.local("x"), sub(c.arg("x"), shift / 2.75)),
      ret(add(mul(7.5625, mul(x(), x())), add0))
    ];
    return [
      ifThen(lt(c.arg("x"), 1 / 2.75), [ret(mul(7.5625, mul(c.arg("x"), c.arg("x"))))]),
      ifThen(lt(c.arg("x"), 2 / 2.75), piece(1.5, 0.75)),
      ifThen(lt(c.arg("x"), 2.5 / 2.75), piece(2.25, 0.9375)),
      ...piece(2.625, 0.984375)
    ];
  }
};
HELPERS.tween = { args: ["a", "b", "e"], body: (c) => [ret(add(c.arg("a"), mul(sub(c.arg("b"), c.arg("a")), c.arg("e"))))] };
function caseBody(c, to) {
  const from = c.list("lower");
  const into = c.list(to);
  return [
    setVariable(c.local("r"), ""),
    setVariable(c.local("i"), 0),
    repeat(lengthOf(c.arg("text")), [
      changeVariable(c.local("i"), 1),
      setVariable(c.local("k"), itemNumOf(from, letterOf(v3(c.local("i")), c.arg("text")))),
      ifElse(gt(v3(c.local("k")), 0), [
        setVariable(c.local("r"), join(v3(c.local("r")), itemOf(into, v3(c.local("k")))))
      ], [
        setVariable(c.local("r"), join(v3(c.local("r")), letterOf(v3(c.local("i")), c.arg("text"))))
      ])
    ]),
    ret(v3(c.local("r")))
  ];
}
var CONSTANTS = [
  ["\u03C0", Math.PI],
  ["\u03C4", 2 * Math.PI],
  ["e", Math.E],
  ["\u03C6", (1 + Math.sqrt(5)) / 2],
  ["\u221A2", Math.SQRT2],
  ["\u221A3", Math.sqrt(3)],
  ["\u221A\xBD", Math.SQRT1_2],
  ["ln 2", Math.LN2],
  ["ln 10", Math.LN10],
  ["\u03B3", 0.5772156649015329],
  ["\u221E", Infinity]
];
var CASE_PREFIX = "NovaCode case ";
var CASE_NONE = `${CASE_PREFIX}none`;
var CASE_CAPITALS = [..."ABCDEFGHIJKLMNOPQRSTUVWXYZ", ...Array.from({ length: 223 - 192 }, (_, i) => String.fromCharCode(192 + i)).filter((c) => c !== "\xD7")];
var costumeMenu = (name) => block("looks_costume", {}, { COSTUME: { value: name } }, { shadow: true });
var costumeIs = (what) => block("looks_costumenumbername", {}, { NUMBER_NAME: { value: what } });
var switchCostume = (to) => block("looks_switchcostumeto", {
  COSTUME: typeof to === "object" && to !== null ? { block: to, shadow: costumeMenu("") } : shadowInput(costumeMenu(String(to)))
});
HELPERS.strexact = {
  args: ["a", "b"],
  locals: ["costume", "i", "k"],
  body: (c) => {
    const letter = (s) => letterOf(v3(c.local("i")), c.arg(s));
    const caseOf = (s) => [switchCostume(CASE_NONE), switchCostume(join(CASE_PREFIX, letter(s)))];
    const no = () => [switchCostume(v3(c.local("costume"))), ret(FALSE)];
    return [
      // (= ignores capitals, and reads numbers as numbers: "1.0" = "1")
      ifThen(not(eq(c.arg("a"), c.arg("b"))), [ret(FALSE)]),
      ifThen(not(eq(lengthOf(c.arg("a")), lengthOf(c.arg("b")))), [ret(FALSE)]),
      setVariable(c.local("costume"), costumeIs("number")),
      setVariable(c.local("i"), 0),
      repeat(lengthOf(c.arg("a")), [
        changeVariable(c.local("i"), 1),
        ifThen(not(eq(letter("a"), letter("b"))), no()),
        ...caseOf("a"),
        setVariable(c.local("k"), costumeIs("number")),
        ...caseOf("b"),
        ifThen(not(eq(costumeIs("number"), v3(c.local("k")))), no())
      ]),
      switchCostume(v3(c.local("costume"))),
      ret(TRUE)
    ];
  }
};
var roundNudged = (p) => round(add(p(), mul(mathop("abs", p()), 1e-15)));
HELPERS.roundto = {
  args: ["x", "d"],
  locals: ["p"],
  body: (c) => [
    setVariable(c.local("p"), mul(c.arg("x"), mathop("10 ^", c.arg("d")))),
    ret(div(roundNudged(() => v3(c.local("p"))), mathop("10 ^", c.arg("d"))))
  ]
};
HELPERS.isnumber = { args: ["x"], body: (c) => [ifThen(eq(mul(c.arg("x"), 1), c.arg("x")), [ret(TRUE)]), ret(FALSE)] };

// src/compiler/passes/crypto-more.ts
var CRYPTO2 = {
  ENCRYPT: AES.ENCRYPT,
  DECRYPT: AES.DECRYPT,
  UUID: "sb_crypto_uuid",
  TOKEN: "sb_crypto_token",
  SECURE_RANDOM: "sb_crypto_secure_random"
};
var CRYPTO_INPUTS2 = {
  [CRYPTO2.ENCRYPT]: ["A", "B"],
  [CRYPTO2.DECRYPT]: ["A", "B"],
  [CRYPTO2.UUID]: [],
  [CRYPTO2.TOKEN]: ["A"],
  [CRYPTO2.SECURE_RANDOM]: ["A", "B"]
};
var CRYPTO_FAST = {
  [CRYPTO2.ENCRYPT]: "cryptoencrypt",
  [CRYPTO2.DECRYPT]: "cryptodecrypt",
  [CRYPTO2.UUID]: "cryptouuid",
  [CRYPTO2.TOKEN]: "cryptotoken",
  [CRYPTO2.SECURE_RANDOM]: "cryptorandom"
};
var MAX_TOKEN = 1e4;
var TOKEN_LETTERS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";

// src/runtime/nova-crypto.ts
var ITERATIONS = 1e5;
var SALT = 16;
var IV = 12;
var MAX_TEXT = 1e6;
var str = (v4) => String(v4 ?? "");
var randomBytes = (n) => crypto.getRandomValues(new Uint8Array(n));
var toBase64 = (bytes) => {
  let s = "";
  for (const b of bytes) s += String.fromCharCode(b);
  return btoa(s);
};
var fromBase64 = (t) => Uint8Array.from(atob(t.replace(/\s+/g, "")), (c) => c.charCodeAt(0));
async function keyOf(password, salt, use, iterations = ITERATIONS) {
  const raw = typeof password === "string" ? new TextEncoder().encode(password) : password;
  const base = await crypto.subtle.importKey("raw", raw, "PBKDF2", false, ["deriveKey"]);
  return crypto.subtle.deriveKey({ name: "PBKDF2", salt, iterations, hash: "SHA-256" }, base, { name: "AES-GCM", length: 256 }, false, [use]);
}
function scratchSame(a, b) {
  let n1 = Number(a), n2 = Number(b);
  if (n1 === 0 && a.trim() === "") n1 = NaN;
  else if (n2 === 0 && b.trim() === "") n2 = NaN;
  if (Number.isNaN(n1) || Number.isNaN(n2)) return a.toLowerCase() === b.toLowerCase();
  return n1 === n2;
}
var scratchCodes = /* @__PURE__ */ new Map();
function scratchBytes(text2) {
  const out2 = [];
  for (let i = 0; i < text2.length; i++) {
    const ch = text2[i];
    let code = scratchCodes.get(ch);
    if (code === void 0) {
      code = CHAR_CODES.find((c) => scratchSame(String.fromCharCode(c), ch)) ?? 63;
      scratchCodes.set(ch, code);
    }
    if (code < 128) out2.push(code);
    else out2.push(192 + (code >> 6), 128 + (code & 63));
  }
  return Uint8Array.from(out2);
}
async function decryptScratch(hex, password) {
  if (hex.length % 2 || hex.length < 2 * (AES_SALT + AES_IV + AES_TAG) || !/^[0-9a-f]*$/i.test(hex)) return "";
  const bytes = Uint8Array.from(hex.match(/../g), (h) => parseInt(h, 16));
  const key = await keyOf(scratchBytes(password), bytes.slice(0, AES_SALT), "decrypt", AES_ITERATIONS);
  const plain = await crypto.subtle.decrypt({ name: "AES-GCM", iv: bytes.slice(AES_SALT, AES_SALT + AES_IV) }, key, bytes.slice(AES_SALT + AES_IV));
  return new TextDecoder().decode(plain);
}
async function encrypt(text2, password) {
  try {
    const salt = randomBytes(SALT), iv = randomBytes(IV);
    const key = await keyOf(str(password), salt, "encrypt");
    const data2 = new Uint8Array(await crypto.subtle.encrypt({ name: "AES-GCM", iv }, key, new TextEncoder().encode(str(text2).slice(0, MAX_TEXT))));
    const out2 = new Uint8Array(SALT + IV + data2.length);
    out2.set(salt, 0);
    out2.set(iv, SALT);
    out2.set(data2, SALT + IV);
    return toBase64(out2);
  } catch {
    return "";
  }
}
async function decrypt(text2, password) {
  try {
    if (str(text2).slice(0, AES_PREFIX.length).toLowerCase() === AES_PREFIX) return await decryptScratch(str(text2).slice(AES_PREFIX.length, AES_PREFIX.length + MAX_TEXT * 4), str(password));
    const bytes = fromBase64(str(text2).slice(0, MAX_TEXT * 2));
    if (bytes.length < SALT + IV + 16) return "";
    const key = await keyOf(str(password), bytes.slice(0, SALT), "decrypt");
    const plain = await crypto.subtle.decrypt({ name: "AES-GCM", iv: bytes.slice(SALT, SALT + IV) }, key, bytes.slice(SALT + IV));
    return new TextDecoder().decode(plain);
  } catch {
    return "";
  }
}
function uuid() {
  if (typeof crypto.randomUUID === "function") return crypto.randomUUID();
  const b = randomBytes(16);
  b[6] = b[6] & 15 | 64;
  b[8] = b[8] & 63 | 128;
  const h = [...b].map((x) => x.toString(16).padStart(2, "0")).join("");
  return `${h.slice(0, 8)}-${h.slice(8, 12)}-${h.slice(12, 16)}-${h.slice(16, 20)}-${h.slice(20)}`;
}
var toNumber = (v4) => {
  const n = typeof v4 === "number" ? v4 : Number(v4);
  return Number.isNaN(n) ? 0 : n;
};
var isInt = (v4) => typeof v4 === "number" ? Number.isNaN(v4) || v4 === Math.trunc(v4) : typeof v4 === "boolean" ? true : !str(v4).includes(".");
function below(n) {
  const limit = Math.floor(4294967296 / n) * n;
  const one = new Uint32Array(1);
  for (; ; ) {
    crypto.getRandomValues(one);
    if (one[0] < limit) return one[0] % n;
  }
}
function unit() {
  const two = crypto.getRandomValues(new Uint32Array(2));
  return ((two[0] >>> 5) * 67108864 + (two[1] >>> 6)) / 9007199254740992;
}
function token(length) {
  const n = Math.max(0, Math.min(MAX_TOKEN, Math.round(toNumber(length))));
  let out2 = "";
  for (let i = 0; i < n; i++) out2 += TOKEN_LETTERS[below(TOKEN_LETTERS.length)];
  return out2;
}
function secureRandom(from, to) {
  const a = toNumber(from), b = toNumber(to);
  const low = Math.min(a, b), high = Math.max(a, b);
  if (low === high) return low;
  if (isInt(from) && isInt(to)) {
    const span = high - low + 1;
    return low + (Number.isSafeInteger(span) && span <= 4294967296 ? below(span) : Math.floor(unit() * span));
  }
  return unit() * (high - low) + low;
}
var RUN = {
  [CRYPTO_FAST[CRYPTO2.ENCRYPT]]: { inputs: ["A", "B"], text: "encrypt [A] with password [B]", run: (a) => encrypt(a.A, a.B) },
  [CRYPTO_FAST[CRYPTO2.DECRYPT]]: { inputs: ["A", "B"], text: "decrypt [A] with password [B]", run: (a) => decrypt(a.A, a.B) },
  [CRYPTO_FAST[CRYPTO2.UUID]]: { inputs: [], text: "random UUID", run: () => uuid() },
  [CRYPTO_FAST[CRYPTO2.TOKEN]]: { inputs: ["A"], text: "random token of length [A]", run: (a) => token(a.A) },
  [CRYPTO_FAST[CRYPTO2.SECURE_RANDOM]]: { inputs: ["A", "B"], text: "secure random [A] to [B]", run: (a) => secureRandom(a.A, a.B) }
};

// src/langs/js/extras.ts
var num2 = (v4) => {
  const n = Number(v4);
  return Number.isFinite(n) ? n : 0;
};
var mod2 = (a, b) => {
  const r = a % b;
  return r !== 0 && r < 0 !== b < 0 ? r + b : r;
};
var sinD = (d) => Math.round(Math.sin(Math.PI * d / 180) * 1e10) / 1e10;
var cosD = (d) => Math.round(Math.cos(Math.PI * d / 180) * 1e10) / 1e10;
function hash01(seed) {
  let t = sinD(seed * 12.9898 + 78.233) * 43758.5453;
  t -= Math.floor(t);
  t = sinD(t * 311.7 + seed * 0.1731) * 24634.6345;
  return t - Math.floor(t);
}
function seedOf(seed) {
  if (typeof seed === "number") return seed;
  const s = String(seed ?? "");
  if (s.trim() !== "" && Number.isFinite(Number(s))) return Number(s);
  let h = 7;
  for (const ch of s) {
    const c = ch.toLowerCase().charCodeAt(0);
    const known = c >= 9 && c <= 13 || c >= 32 && c <= 126 || c >= 160 && c <= 255;
    h = mod2(h * 31 + (known ? c : 63), 1000003);
  }
  return h;
}
function seededRandom(a, b, seed) {
  const h = hash01(seedOf(seed));
  const lo = num2(a), hi = num2(b);
  if (!String(a).includes(".") && !String(b).includes(".")) {
    return lo > hi ? hi + Math.floor(h * (lo - hi + 1)) : lo + Math.floor(h * (hi - lo + 1));
  }
  return lo + h * (hi - lo);
}
function noise(x) {
  const v4 = num2(x), i = Math.floor(v4), f = v4 - i, u = f * f * (3 - 2 * f);
  const p = hash01(i), q = hash01(i + 1);
  return p + (q - p) * u;
}
var P = 1048573;
var M = 648027;
var A1 = 395213;
var A2 = 791401;
var hashN = (n) => {
  const q = mod2(n, P);
  return mod2(mod2(q * M + A1, P) * q + A2, P);
};
var fade = (t) => t * t * t * (t * (t * 6 - 15) + 10);
function gradient(pos, seed) {
  const dims = pos.length;
  const hs = hashN(seed);
  const i = pos.map(Math.floor), f = pos.map((p, k) => p - i[k]);
  const h0 = hashN(i[0] + hs), h1 = hashN(i[0] + 1 + hs);
  const corner = {};
  for (const [p, hp] of [["0", h0], ["1", h1]]) {
    corner[`${p}0`] = hashN(hp + i[1]);
    corner[`${p}1`] = hashN(hp + i[1] + 1);
  }
  if (dims === 3) for (const p of ["00", "01", "10", "11"]) {
    corner[`${p}0`] = hashN(corner[p] + i[2]);
    corner[`${p}1`] = hashN(corner[p] + i[2] + 1);
  }
  const keys = dims === 2 ? ["00", "01", "10", "11"] : ["000", "001", "010", "011", "100", "101", "110", "111"];
  const n = {};
  for (const k of keys) {
    const h = corner[k];
    const d = (a) => k[a] === "0" ? f[a] : f[a] - 1;
    const t = mod2(h, 1024) / 512 - 1;
    const s = t * (0.7854 + 0.2146 * (t * t));
    const s2 = s * s;
    const flat = ((1 - s2) * d(0) + 2 * s * d(1)) / (1 + s2);
    if (dims === 2) n[k] = flat * (1 - 2 * Math.floor(h / 524288));
    else {
      const b = mod2(h, 2048), z = (h - b) / 524288 - 1;
      n[k] = flat * (1 - 2 * Math.floor(b / 1024)) * Math.sqrt(1 - z * z) + z * d(2);
    }
  }
  const u = f.map(fade);
  let level = keys.map((k) => n[k]);
  for (let a = dims - 1; a >= 0; a--) {
    const next = [];
    for (let k = 0; k < level.length; k += 2) next.push(level[k] + (level[k + 1] - level[k]) * u[a]);
    level = next;
  }
  return Math.max(0, Math.min(1, level[0] * 0.7071 + 0.5));
}
var noise2 = (x, y, seed) => gradient([num2(x), num2(y)], seedOf(seed));
var noise3 = (x, y, z, seed) => gradient([num2(x), num2(y), num2(z)], seedOf(seed));
function fractalNoise(x, y, z, seed, layers, rough, zoom, threeD = false) {
  const n = Math.max(1, Math.min(8, Math.round(num2(layers)))), r = Math.max(0, num2(rough)), zm = num2(zoom) || 1;
  const shift = [0.31, 0.47, 0.19];
  const pos = threeD ? [num2(x), num2(y), num2(z)] : [num2(x), num2(y)];
  const s = seedOf(seed);
  let total = 0, norm = 0, amp = 1, m = 1;
  for (let k = 0; k < n; k++) {
    total += gradient(pos.map((p, a) => p / zm * m + k * shift[a]), s + k) * amp;
    norm += amp;
    amp *= r;
    m *= 2;
  }
  return Math.max(0, Math.min(1, total / norm));
}
var bounceOut = (x) => {
  if (x < 1 / 2.75) return 7.5625 * x * x;
  if (x < 2 / 2.75) {
    x -= 1.5 / 2.75;
    return 7.5625 * x * x + 0.75;
  }
  if (x < 2.5 / 2.75) {
    x -= 2.25 / 2.75;
    return 7.5625 * x * x + 0.9375;
  }
  x -= 2.625 / 2.75;
  return 7.5625 * x * x + 0.984375;
};
var EASE_IN = {
  linear: (t) => t,
  sine: (t) => 1 - cosD(t * 90),
  quad: (t) => t * t,
  cubic: (t) => t * t * t,
  quart: (t) => t * t * t * t,
  quint: (t) => t * t * t * t * t,
  expo: (t) => t === 0 || t === 1 ? t : Math.exp((10 * t - 10) * Math.LN2),
  circ: (t) => 1 - Math.sqrt(1 - t * t),
  back: (t) => 2.70158 * t * t * t - 1.70158 * t * t,
  elastic: (t) => t === 0 || t === 1 ? t : -(Math.exp((10 * t - 10) * Math.LN2) * sinD((t * 10 - 10.75) * 120)),
  bounce: (t) => 1 - bounceOut(1 - t)
};
function ease(t, type = "linear", dir = "inout") {
  const f = EASE_IN[type] ?? EASE_IN.linear;
  const x = Math.max(0, Math.min(1, num2(t)));
  if (x === 0 || x === 1) return x;
  if (dir === "in") return f(x);
  if (dir === "out") return 1 - f(1 - x);
  if (dir === "outin") return x < 0.5 ? (1 - f(1 - 2 * x)) / 2 : 0.5 + f(2 * x - 1) / 2;
  return x < 0.5 ? f(2 * x) / 2 : 1 - f(2 - 2 * x) / 2;
}
var tween = (a, b, t, type, dir) => num2(a) + (num2(b) - num2(a)) * ease(t, type, dir);
var textBetween = (text2, start, end) => {
  const s = String(text2), a = String(start), b = String(end);
  const i = s.indexOf(a);
  if (i < 0) return "";
  const j = s.indexOf(b, i + a.length);
  return j < 0 ? "" : s.slice(i + a.length, j);
};
function textCase(text2, style) {
  const words3 = String(text2).replace(/([a-z0-9])([A-Z])/g, "$1 $2").split(/[\s_-]+/).filter(Boolean);
  const cap = (w) => w.charAt(0).toUpperCase() + w.slice(1).toLowerCase();
  switch (style) {
    case "Title Case":
      return words3.map(cap).join(" ");
    case "Sentence case": {
      const s = words3.join(" ").toLowerCase();
      return s.charAt(0).toUpperCase() + s.slice(1);
    }
    case "camelCase":
      return words3.map((w, i) => i ? cap(w) : w.toLowerCase()).join("");
    case "snake_case":
      return words3.map((w) => w.toLowerCase()).join("_");
    case "kebab-case":
      return words3.map((w) => w.toLowerCase()).join("-");
  }
  return String(text2);
}
var utf82 = (s) => new TextEncoder().encode(s);
var fromUtf82 = (b) => new TextDecoder().decode(b);
function encodeText(text2, format) {
  const s = String(text2);
  if (format === "URL") return encodeURIComponent(s);
  if (format === "hex") return [...utf82(s)].map((b) => b.toString(16).padStart(2, "0")).join("");
  let bin = "";
  for (const b of utf82(s)) bin += String.fromCharCode(b);
  return btoa(bin);
}
function decodeText(text2, format) {
  const s = String(text2);
  try {
    if (format === "URL") return decodeURIComponent(s);
    if (format === "hex") return fromUtf82(Uint8Array.from((s.match(/../g) ?? []).map((h) => parseInt(h, 16) || 0)));
    return fromUtf82(Uint8Array.from(atob(s), (c) => c.charCodeAt(0)));
  } catch {
    return "";
  }
}
var textDelete = (text2, from, to) => {
  const s = [...String(text2)];
  const a = Math.max(1, Math.round(num2(from))), b = Math.round(num2(to));
  if (b < a) return s.join("");
  s.splice(a - 1, b - a + 1);
  return s.join("");
};
var textInsert = (text2, what, at) => {
  const s = [...String(text2)];
  const i = Math.max(0, Math.min(s.length, Math.round(num2(at)) - 1));
  s.splice(i, 0, String(what));
  return s.join("");
};
function formatNumber(n, style) {
  const x = num2(n);
  if (style === "1,234") return x.toLocaleString("en-US", { maximumFractionDigits: 20 });
  if (style === "2 decimals") return x.toFixed(2);
  if (style === "scientific") return x.toExponential(2);
  const a = Math.abs(x);
  for (const [v4, u] of [[1e12, "T"], [1e9, "B"], [1e6, "M"], [1e3, "K"]]) if (a >= v4) return `${Math.round(x / v4 * 10) / 10}${u}`;
  return String(Math.round(x * 10) / 10);
}
var textToNumbers = (text2) => [...String(text2)].map((ch) => {
  const c = ch.charCodeAt(0);
  return String(c <= 999 ? c : 63).padStart(3, "0");
}).join("");
var numbersToText = (codes) => (String(codes).match(/\d{3}/g) ?? []).map((c) => String.fromCharCode(Number(c))).join("");
var hex2 = (n) => Math.max(0, Math.min(255, Math.round(n))).toString(16).padStart(2, "0");
var rgb = (r, g, b) => `#${hex2(num2(r))}${hex2(num2(g))}${hex2(num2(b))}`;
var parts = (c) => {
  const m = /^#?([0-9a-f]{6})$/i.exec(String(c).trim());
  if (!m) return [0, 0, 0];
  return [parseInt(m[1].slice(0, 2), 16), parseInt(m[1].slice(2, 4), 16), parseInt(m[1].slice(4, 6), 16)];
};
var colourChannel = (c, part) => parts(c)[part === "green" ? 1 : part === "blue" ? 2 : 0];
var blend = (a, b, by) => {
  const x = parts(a), y = parts(b), t = num2(by);
  return rgb(x[0] + (y[0] - x[0]) * t, x[1] + (y[1] - x[1]) * t, x[2] + (y[2] - x[2]) * t);
};
var circlesTouch = (x1, y1, r1, x2, y2, r2) => Math.hypot(num2(x1) - num2(x2), num2(y1) - num2(y2)) <= num2(r1) + num2(r2);
var inBox = (x, y, x1, y1, x2, y2) => num2(x) >= Math.min(num2(x1), num2(x2)) && num2(x) <= Math.max(num2(x1), num2(x2)) && num2(y) >= Math.min(num2(y1), num2(y2)) && num2(y) <= Math.max(num2(y1), num2(y2));
var clock = (secs) => {
  const s = Math.floor(Math.abs(num2(secs))), h = Math.floor(s / 3600), m = Math.floor(s % 3600 / 60), r = s % 60;
  return h ? `${h}:${String(m).padStart(2, "0")}:${String(r).padStart(2, "0")}` : `${m}:${String(r).padStart(2, "0")}`;
};
var toward = (from, to, step) => {
  const a = num2(from), b = num2(to), s = Math.abs(num2(step));
  return Math.abs(b - a) <= s ? b : a + Math.sign(b - a) * s;
};
var directionTo = (x1, y1, x2, y2) => {
  const d = 90 - Math.atan2(num2(y2) - num2(y1), num2(x2) - num2(x1)) * 180 / Math.PI;
  return d > 180 ? d - 360 : d;
};
var turnBetween = (a, b) => {
  const d = mod2(num2(b) - num2(a) + 180, 360) - 180;
  return d === -180 ? 180 : d;
};
var rotl2 = (x, n) => {
  const v4 = num2(x) >>> 0, k = mod2(Math.round(num2(n)), 32);
  return (v4 << k | v4 >>> 32 - k) >>> 0;
};
var rotr2 = (x, n) => {
  const v4 = num2(x) >>> 0, k = mod2(Math.round(num2(n)), 32);
  return (v4 >>> k | v4 << 32 - k) >>> 0;
};
var reflect = (a, point) => {
  const p = num2(point), arr = [...a];
  const cut = Math.ceil(p);
  const keep = p % 1 !== 0 ? [arr[Math.floor(p)]] : [];
  const left = arr.slice(0, Math.floor(p)).reverse(), right = arr.slice(p % 1 !== 0 ? cut : cut).reverse();
  return [...left, ...keep, ...right];
};
function hashText(text2, algo) {
  const s = String(text2);
  return algo === "SHA-1" ? sha1(s) : algo === "MD5" ? md5(s) : algo === "CRC32" ? crc32(s) : sha256(s);
}
var CRYPTO3 = {
  hashText,
  quickHash: (t) => fnv1a(String(t)),
  shiftLetters: (t, n) => caesar(String(t), String(n)),
  vigenere: (t, k, mode) => vigenere(String(t), String(k), mode),
  xorHex: (t, k) => xorhex(String(t), String(k)),
  unxorHex: (h, k) => unxorhex(String(h), String(k)),
  encrypt,
  decrypt,
  uuid,
  token,
  secureRandom
};

// src/langs/js/runtime.ts
var Stop = class {
  nova = "stop";
};
var STOP = new Stop();
var isStop = (e) => e instanceof Stop;
var ACTOR_API = "name nova x y direction size visible costumeNumber costumeName volume draggable rotationStyle isClone onStart onStop onKey onKeyUp watch onMessage onAnyMessage every onClick onClone onBackdrop stopOthers move turn goTo setXY changeX changeY glide glideTo point pointTowards bounceOnEdge switchCostume nextCostume say think sayFor thinkFor show hide changeSize setEffect changeEffect clearEffects effect goToFront goToBack goForward clone deleteClone stepToward myId myData previousCostume stopSpeaking costumeSize gotoLayer layer placeBy setStretch changeStretch stretchX stretchY bounceOff changeXY keepOnStage pointXY toStage distanceXY directionToward mouseOver touchingRect soundEffect soundLength playAll playSoundAt loopSound pauseSound resumeSound stopSound isPlaying soundSpeed setPenHue changePenHue setPenShade changePenShade stampCostume fillCircle fillRect fillTriangle print printSize printColour printWidth touching touchingColor colorTouchingColor distanceTo playSound playSoundUntilDone stopSounds setSoundEffect changeSoundEffect clearSoundEffects setVolume changeVolume penDown penUp setPenColor setPenParam changePenParam setPenSize changePenSize stamp propertyOf".split(" ");
var DEFAULT_LOOK = { x: 0, y: 0, direction: 90, size: 100, visible: true, costume: 0, rotationStyle: "all around", effects: {} };
var num3 = (v4) => {
  const n = Number(v4);
  return Number.isFinite(n) ? n : 0;
};
var wrapDir = (d) => {
  const r = ((num3(d) + 180) % 360 + 360) % 360 - 180;
  return r === -180 ? 180 : r;
};
var MAX_CLONES = 300;
var Actor = class {
  name;
  /** @internal */
  nova;
  /** @internal */
  $look = { ...DEFAULT_LOOK, effects: {} };
  /** @internal */
  $id = null;
  /** @internal */
  $from = null;
  /** @internal */
  $clones = /* @__PURE__ */ new Set();
  /** @internal */
  $dead = false;
  /** @internal */
  $costumes = [];
  /** @internal */
  $sounds = [];
  /** @internal */
  $pen = { down: false, hue: 66.66, saturation: 100, brightness: 100, transparency: 0, size: 1 };
  /** @internal */
  $fx = { volume: 100, pitch: 0, pan: 0 };
  /** @internal */
  $playing = /* @__PURE__ */ new Set();
  /** @internal */
  $said = 0;
  /** @internal */
  $draggable = false;
  /** @internal */
  $isStage = false;
  /** @internal Its ThreadID (shared by its subactors), and a count bumped when that ID is stopped. */
  $tid = "";
  /** @internal */
  $stopGen = 0;
  /** @internal Subactors are numbered from 1 (lowest free); the actor itself is 0. */
  $num = 0;
  /** @internal The value a subactor was made with ("create subactor with data"). */
  $data = "";
  /** @internal The number of the newest subactor (on the actor). */
  $lastClone = 0;
  /** @internal Each costume's size (from the project). */
  $costumeInfo = [];
  /** @internal How fast its sounds play (1: normal), and its printed letters. */
  $soundSpeed = 1;
  $printing = { size: 12, colour: "#000000" };
  constructor(nova2, name) {
    this.nova = nova2;
    this.name = name;
  }
  onStart(fn) {
    this.nova.hat("start", fn, this);
  }
  onStop(fn) {
    this.nova.hat("stop", fn, this);
  }
  onKey(key, fn) {
    this.nova.hat(`key:${key}`, fn, this);
  }
  onMessage(name, fn) {
    this.nova.hat(`message:${name}`, fn, this);
  }
  onAnyMessage(fn) {
    this.nova.hat("any-message", fn, this);
  }
  every(seconds, fn) {
    this.nova.every(seconds, fn, this);
  }
  onClick(fn) {
    this.nova.hat("click", fn, this);
  }
  onClone(fn) {
    this.nova.hat("clone", fn, this);
  }
  onBackdrop(name, fn) {
    this.nova.hat(`backdrop:${name}`, fn, this);
  }
  onKeyUp(key, fn) {
    this.nova.hat(`keyup:${key}`, fn, this);
  }
  /** Watch something each frame: 'changes' (not at the start), 'true' (each time it becomes true), 'while' (again and again while true). */
  watch(mode, test, fn) {
    this.nova.watch(mode, test, fn, this);
  }
  stopOthers() {
  }
  /** @internal A deleted subactor's scripts end at their next step. */
  live() {
    if (this.$dead) throw STOP;
  }
  get host() {
    return this.nova.stageHost;
  }
  /** @internal Tell the screen how it looks now. */
  redraw() {
    if (this.$id !== null) this.host?.update(this.$id, this.$look);
  }
  // ------------------------------------------------------------ motion
  get x() {
    return this.$look.x;
  }
  set x(v4) {
    this.setXY(v4, this.$look.y);
  }
  get y() {
    return this.$look.y;
  }
  set y(v4) {
    this.setXY(this.$look.x, v4);
  }
  get direction() {
    return this.$look.direction;
  }
  set direction(v4) {
    this.point(v4);
  }
  setXY(x, y) {
    this.live();
    const nx = num3(x), ny = num3(y);
    const was = this.$look;
    if (this.$pen.down && this.host) this.host.penLine(this.$pen, was.x, was.y, nx, ny);
    this.$look = { ...was, x: nx, y: ny };
    this.redraw();
    this.moveBubble();
  }
  changeX(d) {
    this.setXY(this.$look.x + num3(d), this.$look.y);
  }
  changeY(d) {
    this.setXY(this.$look.x, this.$look.y + num3(d));
  }
  move(steps) {
    const r = (90 - this.$look.direction) * Math.PI / 180;
    this.setXY(this.$look.x + num3(steps) * Math.cos(r), this.$look.y + num3(steps) * Math.sin(r));
  }
  turn(degrees2) {
    this.point(this.$look.direction + num3(degrees2));
  }
  point(d) {
    this.live();
    this.$look = { ...this.$look, direction: wrapDir(num3(d)) };
    this.redraw();
  }
  /** Where something is: '_mouse_', '_random_', or an actor's name. */
  placeOf(what) {
    const w = String(what);
    if (w === "_mouse_") {
      const m = this.nova.mouse();
      return [m.x, m.y];
    }
    if (w === "_random_") {
      const W = this.host?.width ?? 480, H = this.host?.height ?? 360;
      return [Math.round(Math.random() * W - W / 2), Math.round(Math.random() * H - H / 2)];
    }
    const a = this.nova.actorNamed(w);
    return a ? [a.$look.x, a.$look.y] : null;
  }
  goTo(x, y) {
    if (y !== void 0) {
      this.setXY(x, y);
      return;
    }
    const p = this.placeOf(x);
    if (p) this.setXY(p[0], p[1]);
  }
  async glide(seconds, x, y) {
    const x0 = this.$look.x, y0 = this.$look.y, x1 = num3(x), y1 = num3(y), ms = num3(seconds) * 1e3;
    const start = performance.now();
    while (true) {
      const t = ms > 0 ? (performance.now() - start) / ms : 1;
      if (t >= 1) break;
      this.setXY(x0 + (x1 - x0) * t, y0 + (y1 - y0) * t);
      await this.nova.frame(this);
    }
    this.setXY(x1, y1);
  }
  async glideTo(seconds, what) {
    const p = this.placeOf(what);
    if (p) await this.glide(seconds, p[0], p[1]);
  }
  /** One step toward a point, this many steps long (landing on it when close enough). */
  stepToward(x, y, steps) {
    const dx = num3(x) - this.$look.x, dy = num3(y) - this.$look.y, d = Math.hypot(dx, dy), s = Math.abs(num3(steps));
    if (d <= s || d === 0) this.setXY(x, y);
    else this.setXY(this.$look.x + dx / d * s, this.$look.y + dy / d * s);
  }
  pointTowards(what) {
    const p = this.placeOf(what);
    if (!p) return;
    const dx = p[0] - this.$look.x, dy = p[1] - this.$look.y;
    if (dx || dy) this.point(90 - Math.atan2(dy, dx) * 180 / Math.PI);
  }
  get rotationStyle() {
    return this.$look.rotationStyle;
  }
  set rotationStyle(v4) {
    this.$look = { ...this.$look, rotationStyle: v4 === "left-right" || v4 === "don't rotate" ? v4 : "all around" };
    this.redraw();
  }
  bounceOnEdge() {
    this.live();
    const b = this.$id !== null ? this.host?.bounds(this.$id) : null;
    if (!b || !this.host) return;
    const W = this.host.width / 2, H = this.host.height / 2;
    const dl = Math.max(0, -W - b.left), dr = Math.max(0, b.right - W), dt = Math.max(0, b.top - H), db = Math.max(0, -H - b.bottom);
    if (!(dl || dr || dt || db)) return;
    const edge = [["left", dl], ["right", dr], ["top", dt], ["bottom", db]].sort((a, c) => c[1] - a[1])[0][0];
    const r = (90 - this.$look.direction) * Math.PI / 180;
    let dx = Math.cos(r), dy = Math.sin(r);
    if (edge === "left") dx = Math.max(0.2, Math.abs(dx));
    else if (edge === "right") dx = -Math.max(0.2, Math.abs(dx));
    if (edge === "top") dy = -Math.max(0.2, Math.abs(dy));
    else if (edge === "bottom") dy = Math.max(0.2, Math.abs(dy));
    this.point(90 - Math.atan2(dy, dx) * 180 / Math.PI);
    this.setXY(this.$look.x + dl - dr, this.$look.y + db - dt);
  }
  // ------------------------------------------------------------ looks
  get costumeNumber() {
    return this.$look.costume + 1;
  }
  get costumeName() {
    return this.$costumes[this.$look.costume] ?? "";
  }
  /** By name, or by number (from 1, going round), or "next costume" / "previous costume" / "random costume". */
  switchCostume(v4) {
    this.live();
    const n = this.$costumes.length;
    if (!n) return;
    const s = String(v4);
    let i = this.$costumes.indexOf(s);
    if (i < 0) {
      if (s === "next costume") i = this.$look.costume + 1;
      else if (s === "previous costume") i = this.$look.costume - 1;
      else if (s === "random costume") i = this.$look.costume + 1 + Math.floor(Math.random() * Math.max(1, n - 1));
      else if (typeof v4 === "number" || s.trim() !== "" && Number.isFinite(Number(s))) i = Math.round(num3(v4)) - 1;
      else return;
    }
    this.$look = { ...this.$look, costume: (i % n + n) % n };
    this.redraw();
  }
  nextCostume() {
    this.switchCostume("next costume");
  }
  get size() {
    return this.$look.size;
  }
  set size(v4) {
    this.live();
    this.$look = { ...this.$look, size: Math.max(0, num3(v4)) };
    this.redraw();
    this.moveBubble();
  }
  changeSize(by) {
    this.size = this.$look.size + num3(by);
  }
  get visible() {
    return this.$look.visible;
  }
  set visible(v4) {
    this.live();
    this.$look = { ...this.$look, visible: !!v4 };
    this.redraw();
    if (!v4) this.bubbleText(null, "");
  }
  show() {
    this.visible = true;
  }
  hide() {
    this.visible = false;
  }
  effect(name) {
    return this.$look.effects[String(name).toLowerCase()] ?? 0;
  }
  setEffect(name, v4) {
    this.live();
    const k = String(name).toLowerCase();
    this.$look = { ...this.$look, effects: { ...this.$look.effects, [k]: clampEffect(k, num3(v4)) } };
    this.redraw();
  }
  changeEffect(name, by) {
    this.setEffect(name, this.effect(name) + num3(by));
  }
  clearEffects() {
    this.live();
    this.$look = { ...this.$look, effects: {} };
    this.redraw();
  }
  goToFront() {
    this.live();
    if (this.$id !== null) this.host?.order(this.$id, "front");
  }
  goToBack() {
    this.live();
    if (this.$id !== null) this.host?.order(this.$id, "back");
  }
  goForward(n) {
    this.live();
    if (this.$id !== null) this.host?.order(this.$id, Math.round(num3(n)));
  }
  // speech
  /** @internal */
  $bubble = null;
  bubbleText(kind, text2) {
    this.$bubble = kind && text2 !== "" ? { kind, text: text2 } : null;
    if (this.$id !== null) this.host?.bubble(this.$id, this.$bubble?.kind ?? null, this.$bubble?.text ?? "");
  }
  moveBubble() {
    if (this.$bubble && this.$id !== null) this.host?.bubble(this.$id, this.$bubble.kind, this.$bubble.text);
  }
  say(text2) {
    this.live();
    this.$said++;
    this.bubbleText("say", show(text2));
  }
  think(text2) {
    this.live();
    this.$said++;
    this.bubbleText("think", show(text2));
  }
  async sayFor(text2, seconds) {
    this.say(text2);
    const n = this.$said;
    await this.nova.wait(seconds, this);
    if (this.$said === n) this.bubbleText(null, "");
  }
  async thinkFor(text2, seconds) {
    this.think(text2);
    const n = this.$said;
    await this.nova.wait(seconds, this);
    if (this.$said === n) this.bubbleText(null, "");
  }
  // ------------------------------------------------------------ subactors
  get isClone() {
    return this.$from !== null;
  }
  /** A subactor of this actor ('_myself_') or of another, by name. */
  clone(of = "_myself_") {
    this.live();
    const name = String(of);
    const from = name === "_myself_" || name === "" ? this : this.nova.actorNamed(name);
    return from ? this.nova.cloneOf(from) : null;
  }
  deleteClone() {
    if (!this.$from) return;
    this.nova.removeClone(this);
    throw STOP;
  }
  // ------------------------------------------------------------ sensing
  /** '_mouse_', '_edge_', or an actor's name (any of its subactors too). */
  touching(what) {
    this.live();
    if (this.$id === null || !this.host || !this.$look.visible) return false;
    const w = String(what);
    if (w === "_mouse_") {
      const m = this.nova.mouse();
      return this.host.touchingPoint(this.$id, m.x, m.y);
    }
    if (w === "_edge_") {
      const b = this.host.bounds(this.$id);
      const W = this.host.width / 2, H = this.host.height / 2;
      return !!b && (b.left < -W || b.right > W || b.bottom < -H || b.top > H);
    }
    const ids = this.nova.instancesOf(w).filter((a) => a !== this && a.$id !== null && a.$look.visible).map((a) => a.$id);
    return ids.length > 0 && this.host.touching(this.$id, ids);
  }
  touchingColor(c) {
    this.live();
    return this.$id !== null && !!this.host?.touchingColor(this.$id, rgbOf(c));
  }
  colorTouchingColor(mine, c) {
    this.live();
    return this.$id !== null && !!this.host?.touchingColor(this.$id, rgbOf(c), rgbOf(mine));
  }
  distanceTo(what) {
    const p = this.placeOf(what);
    return p ? Math.hypot(p[0] - this.$look.x, p[1] - this.$look.y) : 1e4;
  }
  get draggable() {
    return this.$draggable;
  }
  set draggable(v4) {
    this.$draggable = !!v4;
  }
  // ------------------------------------------------------------ sound
  soundIndex(v4) {
    const n = this.$sounds.length;
    if (!n) return -1;
    const s = String(v4);
    const i = this.$sounds.indexOf(s);
    if (i >= 0) return i;
    return typeof v4 === "number" || s.trim() !== "" && Number.isFinite(Number(s)) ? ((Math.round(num3(v4)) - 1) % n + n) % n : -1;
  }
  playSound(v4) {
    this.live();
    const i = this.soundIndex(v4);
    const p = i >= 0 ? this.nova.stageHost?.playSound(this.$isStage ? "" : this.name, i, this.$fx) ?? null : null;
    if (p) {
      this.$playing.add(p);
      void p.done.then(() => this.$playing.delete(p));
    }
    return p;
  }
  async playSoundUntilDone(v4) {
    const p = this.playSound(v4);
    if (!p) return;
    await Promise.race([p.done, new Promise((_, reject) => {
      const w = { reject };
      this.nova.hold(w);
      void p.done.then(() => this.nova.release(w));
    })]);
    this.live();
  }
  stopSounds() {
    for (const p of this.$playing) p.stop();
    this.$playing.clear();
  }
  fxChanged() {
    for (const p of this.$playing) p.setFx(this.$fx);
  }
  setSoundEffect(name, v4) {
    const k = String(name).toLowerCase();
    if (k !== "pitch" && k !== "pan") return;
    this.$fx = { ...this.$fx, [k]: clampSoundFx(k, num3(v4)) };
    this.fxChanged();
  }
  changeSoundEffect(name, by) {
    const k = String(name).toLowerCase();
    this.setSoundEffect(k, (this.$fx[k] ?? 0) + num3(by));
  }
  clearSoundEffects() {
    this.$fx = { ...this.$fx, pitch: 0, pan: 0 };
    this.fxChanged();
  }
  get volume() {
    return this.$fx.volume;
  }
  set volume(v4) {
    this.$fx = { ...this.$fx, volume: clampSoundFx("volume", num3(v4)) };
    this.fxChanged();
  }
  setVolume(v4) {
    this.volume = num3(v4);
  }
  changeVolume(by) {
    this.volume = this.$fx.volume + num3(by);
  }
  // ------------------------------------------------------------ pen
  penDown() {
    this.live();
    this.$pen = { ...this.$pen, down: true };
    this.host?.penLine(this.$pen, this.$look.x, this.$look.y, this.$look.x, this.$look.y);
  }
  penUp() {
    this.$pen = { ...this.$pen, down: false };
  }
  setPenColor(c) {
    this.$pen = { ...this.$pen, ...penColourOf(c), transparency: 0 };
  }
  /** 'color', 'saturation', 'brightness' or 'transparency' (0–100; colour goes round). */
  setPenParam(param, v4) {
    const k = String(param).toLowerCase();
    const key = k === "color" || k === "colour" ? "hue" : k;
    if (!["hue", "saturation", "brightness", "transparency"].includes(key)) return;
    const val = key === "hue" ? (num3(v4) % 100 + 100) % 100 : Math.max(0, Math.min(100, num3(v4)));
    this.$pen = { ...this.$pen, [key]: val };
  }
  changePenParam(param, by) {
    const k = String(param).toLowerCase();
    const key = k === "color" || k === "colour" ? "hue" : k;
    this.setPenParam(param, num3(this.$pen[key]) + num3(by));
  }
  setPenSize(v4) {
    this.$pen = { ...this.$pen, size: Math.max(1, Math.min(1200, num3(v4))) };
  }
  changePenSize(by) {
    this.setPenSize(this.$pen.size + num3(by));
  }
  stamp() {
    this.live();
    if (this.$id !== null) this.host?.stamp(this.$id);
  }
  // ------------------------------------------------------------ actor extras
  get myId() {
    return this.$num;
  }
  get myData() {
    return this.$data;
  }
  previousCostume() {
    this.switchCostume("previous costume");
  }
  stopSpeaking() {
    this.bubbleText(null, "");
  }
  /** A costume's (by name or number) width, height, rotation centre x / y, or drawing mode. */
  costumeSize(costume, what) {
    const s = String(costume);
    let i = this.$costumes.indexOf(s);
    if (i < 0) i = Math.round(num3(costume)) - 1;
    const c = this.$costumeInfo[i];
    if (!c) return what === "drawing mode" ? "" : 0;
    return what === "height" ? c.height : what === "rotation centre x" ? c.cx : what === "rotation centre y" ? c.cy : what === "drawing mode" ? c.mode : c.width;
  }
  get layer() {
    return this.$id !== null ? this.host?.layerOf?.(this.$id) ?? 0 : 0;
  }
  gotoLayer(n) {
    this.live();
    if (this.$id !== null) this.host?.setLayer?.(this.$id, Math.max(1, Math.round(num3(n))));
  }
  /** Just in front of, or just behind, another actor (its original). */
  placeBy(name, where) {
    this.live();
    const o = this.nova.actorNamed(String(name));
    if (o && o !== this && this.$id !== null && o.$id !== null) this.host?.placeBy?.(this.$id, o.$id, where === "behind" ? "behind" : "front");
  }
  get stretchX() {
    return this.$look.stretchX ?? 100;
  }
  get stretchY() {
    return this.$look.stretchY ?? 100;
  }
  setStretch(x, y) {
    this.live();
    this.$look = { ...this.$look, stretchX: num3(x), stretchY: num3(y) };
    this.redraw();
  }
  changeStretch(x, y) {
    this.setStretch(this.stretchX + num3(x), this.stretchY + num3(y));
  }
  changeXY(dx, dy) {
    this.setXY(this.$look.x + num3(dx), this.$look.y + num3(dy));
  }
  pointXY(x, y) {
    const dx = num3(x) - this.$look.x, dy = num3(y) - this.$look.y;
    if (dx || dy) this.point(90 - Math.atan2(dy, dx) * 180 / Math.PI);
  }
  distanceXY(x, y) {
    return Math.hypot(num3(x) - this.$look.x, num3(y) - this.$look.y);
  }
  /** The direction to face the mouse or another actor. */
  directionToward(what) {
    const p = this.placeOf(what);
    if (!p) return this.$look.direction;
    const dx = p[0] - this.$look.x, dy = p[1] - this.$look.y;
    return wrapDir(90 - Math.atan2(dy, dx) * 180 / Math.PI);
  }
  /** Its box's half sizes around where it is (for keeping it on the stage). */
  reach() {
    const b = this.$id !== null ? this.host?.bounds(this.$id) : null;
    return b ? { l: this.$look.x - b.left, r: b.right - this.$look.x, t: b.top - this.$look.y, b: this.$look.y - b.bottom } : { l: 0, r: 0, t: 0, b: 0 };
  }
  keepOnStage() {
    this.live();
    const W = (this.host?.width ?? 480) / 2, H = (this.host?.height ?? 360) / 2, r = this.reach();
    this.setXY(Math.max(-W + r.l, Math.min(W - r.r, this.$look.x)), Math.max(-H + r.b, Math.min(H - r.t, this.$look.y)));
  }
  /** To a spot on the stage: top-left, top, top-right, left, center, right, bottom-left, bottom, bottom-right (all of it showing). */
  toStage(spot) {
    const s = String(spot);
    const W = (this.host?.width ?? 480) / 2, H = (this.host?.height ?? 360) / 2, r = this.reach();
    const x = s.endsWith("left") ? -W + r.l : s.endsWith("right") ? W - r.r : 0;
    const y = s.startsWith("top") ? H - r.t : s.startsWith("bottom") ? -H + r.b : 0;
    this.setXY(x, y);
  }
  /** If touching the thing picked, bounce off it like a mirror, on the side it hit. */
  bounceOff(what) {
    if (!this.touching(what)) return;
    const w = String(what);
    if (w === "_edge_") {
      this.bounceOnEdge();
      return;
    }
    const p = this.placeOf(w);
    if (!p) return;
    const mine = this.reach();
    const dx = (this.$look.x - p[0]) / Math.max(1, mine.l + mine.r), dy = (this.$look.y - p[1]) / Math.max(1, mine.t + mine.b);
    this.point(Math.abs(dx) > Math.abs(dy) ? -this.$look.direction : 180 - this.$look.direction);
    for (let k = 0; k < 20 && this.touching(w); k++) this.move(2);
  }
  /** The mouse is down over it. */
  get mouseOver() {
    const m = this.nova.mouse();
    return m.down && this.touching("_mouse_");
  }
  touchingRect(x1, y1, x2, y2) {
    const b = this.$id !== null ? this.host?.bounds(this.$id) : null;
    if (!b) return false;
    const l = Math.min(num3(x1), num3(x2)), r = Math.max(num3(x1), num3(x2)), bo = Math.min(num3(y1), num3(y2)), t = Math.max(num3(y1), num3(y2));
    return b.left <= r && b.right >= l && b.bottom <= t && b.top >= bo;
  }
  // sound control
  soundLength(v4) {
    const i = this.soundIndex(v4);
    return i >= 0 ? this.nova.stageHost?.soundLength?.(this.$isStage ? "" : this.name, i) ?? 0 : 0;
  }
  start(v4, opts) {
    this.live();
    const i = this.soundIndex(v4);
    const p = i >= 0 ? this.nova.stageHost?.playSound(this.$isStage ? "" : this.name, i, this.$fx, { speed: this.$soundSpeed, ...opts }) ?? null : null;
    if (p) {
      p.index = i;
      this.$playing.add(p);
      void p.done.then(() => this.$playing.delete(p));
    }
    return p;
  }
  playAll() {
    for (let i = 1; i <= this.$sounds.length; i++) this.start(i, {});
  }
  async playSoundAt(v4, secs, wait3 = false) {
    const p = this.start(v4, { offset: Math.max(0, num3(secs)) });
    if (p && wait3) {
      await Promise.race([p.done, new Promise((_, reject) => {
        const w = { reject };
        this.nova.hold(w);
        void p.done.then(() => this.nova.release(w));
      })]);
      this.live();
    }
  }
  loopSound(v4) {
    this.stopSound(v4);
    this.start(v4, { loop: true });
  }
  playingOf(v4) {
    const i = this.soundIndex(v4);
    return [...this.$playing].filter((p) => p.index === i);
  }
  pauseSound(v4) {
    for (const p of this.playingOf(v4)) p.pause?.();
  }
  resumeSound(v4) {
    for (const p of this.playingOf(v4)) p.resume?.();
  }
  stopSound(v4) {
    for (const p of this.playingOf(v4)) {
      p.stop();
      this.$playing.delete(p);
    }
  }
  isPlaying(v4) {
    return this.playingOf(v4).some((p) => !p.paused);
  }
  soundEffect(name) {
    const k = String(name).toLowerCase();
    return k === "pan" ? this.$fx.pan : k === "pitch" ? this.$fx.pitch : 0;
  }
  get soundSpeed() {
    return this.$soundSpeed;
  }
  set soundSpeed(v4) {
    this.$soundSpeed = Math.max(0.05, Math.min(10, num3(v4) || 1));
  }
  // old pen blocks (Scratch 2's hue 0–200 and shade 0–100, 50 normal)
  setPenHue(h) {
    this.setPenParam("color", num3(h) / 2);
  }
  changePenHue(by) {
    this.changePenParam("color", num3(by) / 2);
  }
  $shade = 50;
  setPenShade(v4) {
    this.$shade = (num3(v4) % 200 + 200) % 200;
    const s = this.$shade > 100 ? 200 - this.$shade : this.$shade;
    this.$pen = { ...this.$pen, ...s < 50 ? { brightness: s * 2, saturation: 100 } : { brightness: 100, saturation: (100 - s) * 2 } };
  }
  changePenShade(by) {
    this.setPenShade(this.$shade + num3(by));
  }
  /** Stamp one of its costumes somewhere (it stays as it was). */
  stampCostume(costume, x, y, size, dir) {
    this.live();
    const was = this.$look;
    const pen = this.$pen.down;
    this.$pen = { ...this.$pen, down: false };
    this.switchCostume(costume);
    this.$look = { ...this.$look, x: num3(x), y: num3(y), size: num3(size), direction: wrapDir(num3(dir)), visible: true };
    this.redraw();
    this.stamp();
    this.$look = was;
    this.$pen = { ...this.$pen, down: pen };
    this.redraw();
  }
  // filled shapes and printed text, in the pen colour (on the pen layer)
  fillCircle(x, y, r) {
    this.live();
    this.host?.fill?.({ kind: "circle", x: num3(x), y: num3(y), r: Math.abs(num3(r)) }, penRgba(this.$pen));
  }
  fillRect(x, y, w, h) {
    this.live();
    const a = num3(x), b = num3(y), c = a + num3(w), d = b + num3(h);
    this.host?.fill?.({ kind: "polygon", points: [a, b, c, b, c, d, a, d] }, penRgba(this.$pen));
  }
  fillTriangle(...p) {
    this.live();
    this.host?.fill?.({ kind: "polygon", points: p.map(num3) }, penRgba(this.$pen));
  }
  print(text2, x, y) {
    this.live();
    const [r, g, b] = rgbOf(this.$printing.colour);
    this.host?.print?.(show(text2), num3(x), num3(y), this.$printing.size, [r / 255, g / 255, b / 255, 1]);
  }
  printSize(v4) {
    this.$printing = { ...this.$printing, size: Math.max(1, num3(v4)) };
  }
  printColour(c) {
    this.$printing = { ...this.$printing, colour: String(c) };
  }
  printWidth(text2) {
    return this.host?.textWidth?.(show(text2), this.$printing.size) ?? show(text2).length * this.$printing.size * 0.6;
  }
  /** "[x position] of [actor]": x position, y position, direction, costume #, costume name, size, volume, or a variable. */
  propertyOf(what) {
    switch (String(what)) {
      case "x position":
        return this.x;
      case "y position":
        return this.y;
      case "direction":
        return this.direction;
      case "costume #":
      case "backdrop #":
        return this.costumeNumber;
      case "costume name":
      case "backdrop name":
        return this.costumeName;
      case "size":
        return this.size;
      case "volume":
        return this.volume;
    }
    return this[String(what)];
  }
};
var Nova = class {
  /** The Stage's variables: every file's. */
  shared = {};
  /** Which module is being loaded (hats are told apart by it: the main file's start first). */
  module = "";
  host;
  run = 0;
  stopped = false;
  hats = /* @__PURE__ */ new Map();
  timers = [];
  intervals = [];
  pending = /* @__PURE__ */ new Set();
  threads = 0;
  lastYield = 0;
  frameWaiters = [];
  frameAsked = false;
  lastFrame = 0;
  dt = 1 / 60;
  timerStart = performance.now();
  lastAnswer = "";
  actors = /* @__PURE__ */ new Map();
  keysDown = /* @__PURE__ */ new Set();
  listening = false;
  /** The Stage (its backdrops and sounds): `stage` in code. */
  stage;
  cloneCount = 0;
  watches = [];
  watching = false;
  namedTimers = /* @__PURE__ */ new Map();
  lastMessage = "";
  counts = /* @__PURE__ */ new Map();
  stopwatches = /* @__PURE__ */ new Map();
  edges = /* @__PURE__ */ new Map();
  pausedIds = /* @__PURE__ */ new Set();
  constructor(host) {
    this.host = host;
    this.lastYield = performance.now();
    this.stage = new Actor(this, "Stage");
    this.stage.$isStage = true;
    const scene = host.scene;
    if (scene) {
      this.stage.$costumes = scene.backdrops;
      this.stage.$sounds = scene.sounds;
      this.stage.$look = { ...this.stage.$look, costume: scene.backdrop };
      this.stage.$fx = { ...this.stage.$fx, volume: scene.volume };
      for (const a of scene.actors) this.place(a);
      host.stage?.backdrop(scene.backdrop);
    }
  }
  /** The screen (none: nothing drawn). */
  get stageHost() {
    return this.host.stage;
  }
  place(a) {
    const actor2 = this.actor(a.name);
    actor2.$costumes = a.costumes;
    actor2.$costumeInfo = a.costumeInfo ?? [];
    actor2.$sounds = a.sounds;
    actor2.$draggable = a.draggable;
    actor2.$fx = { ...actor2.$fx, volume: a.volume };
    actor2.$look = { x: a.x, y: a.y, direction: a.direction, size: a.size, visible: a.visible, costume: a.costume, rotationStyle: a.rotationStyle, effects: {} };
    if (this.host.stage) actor2.$id = this.host.stage.create(a.name, actor2.$look);
  }
  // ------------------------------------------------------------ hats
  /** @internal */
  hat(kind, fn, me) {
    let list = this.hats.get(kind);
    if (!list) this.hats.set(kind, list = []);
    list.push({ fn, me, module: this.module, running: /* @__PURE__ */ new Map() });
  }
  /** @internal A hat that watches something each frame (see Actor.watch). */
  watch(mode, test, fn, me) {
    this.watches.push({ mode, test, hat: { fn, me, module: this.module, running: /* @__PURE__ */ new Map() }, last: /* @__PURE__ */ new Map() });
  }
  /** Each frame while running: every watch, for each actor it's for. */
  async checkWatches() {
    for (const w of this.watches) {
      for (const me of this.instances(w.hat)) {
        let v4;
        try {
          v4 = await w.test(me);
        } catch (e) {
          if (!isStop(e)) {
            this.host.failed(e);
            this.stopAll(false);
          }
          return;
        }
        const was = w.last.get(me);
        const sig = typeof v4 === "object" && v4 !== null ? JSON.stringify(v4) : v4;
        w.last.set(me, { v: sig, started: true });
        const running = !!w.hat.running.get(me);
        if (w.mode === "changes") {
          if (was && was.v !== sig) void this.spawn(w.hat, me);
        } else if (w.mode === "true") {
          if (v4 && !(was && was.v) && !running) void this.spawn(w.hat, me);
        } else if (v4 && !running) void this.spawn(w.hat, me);
      }
    }
  }
  startWatching() {
    if (this.watching || !this.watches.length) return;
    this.watching = true;
    const run = this.run;
    const tick = async () => {
      if (this.stopped || run !== this.run) {
        this.watching = false;
        return;
      }
      await this.checkWatches();
      try {
        await this.frame();
      } catch {
        this.watching = false;
        return;
      }
      void tick();
    };
    void tick();
  }
  /** @internal */
  every(seconds, fn, me) {
    this.timers.push({ seconds, fn, me, module: this.module });
  }
  /** Start: every "when program starts" script (the main file's first). */
  start(main) {
    this.stopped = false;
    this.host.status("running");
    this.lastYield = performance.now();
    const starts = [...this.hats.get("start") ?? []].sort((a, b) => Number(b.module === main) - Number(a.module === main));
    for (const h of starts) void this.spawn(h, h.me);
    for (const t of this.timers) {
      const hat = { fn: t.fn, me: t.me, module: t.module, running: /* @__PURE__ */ new Map() };
      this.intervals.push(setInterval(() => {
        for (const me of this.instances(hat)) if (!hat.running.get(me)) void this.spawn(hat, me);
      }, Math.max(1, Number(t.seconds) * 1e3 || 1e3)));
    }
    this.listen();
    this.startWatching();
    this.checkDone();
  }
  /** Run a hat's script: for `me` (an actor or one of its subactors), or with no one (a plain file's). */
  spawn(h, me, ...args) {
    if (this.stopped || me?.$dead) return Promise.resolve();
    this.threads++;
    h.running.set(me, (h.running.get(me) ?? 0) + 1);
    const run = this.run;
    return (async () => {
      try {
        await (me ? h.fn(me, ...args) : h.fn(...args));
      } catch (e) {
        if (!isStop(e) && run === this.run) {
          this.host.failed(e);
          this.stopAll(false);
        }
      } finally {
        this.threads--;
        const n = (h.running.get(me) ?? 1) - 1;
        if (n) h.running.set(me, n);
        else h.running.delete(me);
        this.checkDone();
      }
    })();
  }
  /** Who a hat runs for: an actor and its subactors (a plain file's: just once). */
  instances(h) {
    if (!h.me) return [void 0];
    return [h.me, ...h.me.$clones].filter((a) => !a.$dead);
  }
  /** Nothing running and nothing that could start something (keys, clicks, timers, a stage): finished. */
  checkDone() {
    queueMicrotask(() => {
      if (this.stopped || this.threads > 0) return;
      const waits = [...this.hats.keys()].some((k) => k.startsWith("key:") || k.startsWith("keyup:") || k === "click" || k === "stage-click") || this.timers.length > 0 || this.watches.length > 0 || !!this.host.stage && this.draggables();
      if (!waits) {
        this.stopped = true;
        this.unlisten();
        this.host.status("done");
      }
    });
  }
  draggables() {
    return [...this.actors.values()].some((a) => a.$draggable);
  }
  // ------------------------------------------------------------ stopping
  /** Stop everything (the stop button, or "stop all"). In a script: ends it too. */
  stopAll(fromCode = true) {
    if (!this.stopped) {
      this.stopped = true;
      this.run++;
      for (const i of this.intervals) clearInterval(i);
      this.intervals = [];
      const waiting = [...this.pending, ...this.frameWaiters];
      this.pending.clear();
      this.frameWaiters = [];
      for (const w of waiting) w.reject(STOP);
      this.unlisten();
      for (const a of this.actors.values()) {
        for (const c of [...a.$clones]) this.removeClone(c);
        a.stopSounds();
      }
      this.stage.stopSounds();
      for (const h of this.hats.get("stop") ?? []) {
        try {
          void (h.me ? h.fn(h.me) : h.fn());
        } catch {
        }
      }
      this.host.status("stopped");
    }
    if (fromCode) throw STOP;
  }
  /** In a "try": let a stop through (it isn't an error). */
  passStop(e) {
    if (isStop(e)) throw e;
  }
  // ------------------------------------------------------------ waiting
  /** Wait for the next frame (the screen updates). `me`: an actor's script (a deleted subactor's ends). */
  frame(me) {
    if (this.stopped || me?.$dead) return Promise.reject(STOP);
    if (me && this.pausedIds.size) return this.heldFrame(me);
    if (me?.$stopGen) {
      const g = me.$stopGen;
      return this.rawFrame().then(() => {
        if (me.$stopGen !== g) throw STOP;
      });
    }
    return this.rawFrame();
  }
  /** An actor's next frame while its ThreadID is paused: it waits there until resumed. */
  async heldFrame(me) {
    const g = me.$stopGen;
    do {
      await this.rawFrame();
      if (me.$stopGen !== g || me.$dead) throw STOP;
    } while (this.isPaused(me.$tid));
  }
  rawFrame() {
    if (this.stopped) return Promise.reject(STOP);
    this.lastYield = performance.now();
    return new Promise((resolve, reject) => {
      this.frameWaiters.push({ resolve, reject });
      if (!this.frameAsked) {
        this.frameAsked = true;
        const tick = () => {
          this.frameAsked = false;
          const now = performance.now();
          this.dt = this.lastFrame ? Math.min(0.25, (now - this.lastFrame) / 1e3) : 1 / 60;
          this.lastFrame = now;
          const ws = this.frameWaiters;
          this.frameWaiters = [];
          for (const w of ws) w.resolve();
          this.afterFrame();
        };
        if (typeof requestAnimationFrame === "function" && typeof document !== "undefined" && !document.hidden) requestAnimationFrame(tick);
        else setTimeout(tick, 1e3 / 60);
      }
    });
  }
  /** In "run without screen refresh": let the screen update now and then (so a long loop doesn't freeze it). */
  breathe(me) {
    if (this.stopped || me?.$dead) throw STOP;
    if (performance.now() - this.lastYield <= (this.host.breatheMs ?? 500)) return;
    if (this.host.breatheMs !== void 0) return this.moment();
    return this.frame();
  }
  /** Let other things happen for a moment (no frame to wait for). */
  moment() {
    this.lastYield = performance.now();
    return new Promise((resolve, reject) => {
      const w = { reject: (e) => {
        clearTimeout(t);
        reject(e);
      } };
      const t = setTimeout(() => {
        this.pending.delete(w);
        resolve();
      }, 0);
      this.pending.add(w);
    });
  }
  wait(seconds, me) {
    if (this.stopped || me?.$dead) return Promise.reject(STOP);
    const ms = Math.max(0, Number(seconds) * 1e3 || 0);
    const g = me?.$stopGen;
    return new Promise((resolve, reject) => {
      const w = { reject: (e) => {
        clearTimeout(t);
        reject(e);
      } };
      const t = setTimeout(() => {
        this.pending.delete(w);
        if (me?.$dead || me && me.$stopGen !== g) reject(STOP);
        else resolve();
      }, ms);
      this.pending.add(w);
    }).then(() => me && this.isPaused(me.$tid) ? this.heldFrame(me) : void 0);
  }
  /** Wait until something is true (checked once a frame); with seconds: no longer than that. */
  async waitUntil(test, seconds, me) {
    const until = seconds === void 0 || seconds === null ? Infinity : performance.now() + Number(seconds) * 1e3;
    while (!await test()) {
      if (performance.now() >= until) return;
      await this.frame(me);
    }
  }
  /** @internal Something waiting that a stop must end (a sound playing until done). */
  hold(w) {
    this.pending.add(w);
  }
  release(w) {
    this.pending.delete(w);
  }
  // ------------------------------------------------------------ messages
  broadcast(name, data2) {
    const key = String(name);
    this.lastMessage = key;
    const runs = [];
    for (const h of this.hats.get(`message:${key}`) ?? []) for (const me of this.instances(h)) runs.push(this.spawn(h, me, data2));
    for (const h of this.hats.get("any-message") ?? []) for (const me of this.instances(h)) runs.push(this.spawn(h, me, data2, key));
    return Promise.all(runs).then(() => {
    });
  }
  async broadcastAndWait(name, data2) {
    await this.broadcast(name, data2);
    if (this.stopped) throw STOP;
  }
  // ------------------------------------------------------------ keys
  onKeyDown = (e) => {
    if (e.target?.closest?.("input, textarea")) return;
    const key = keyName(e);
    if (this.keysDown.has(key)) return;
    this.keysDown.add(key);
    this.hitKeys.add(key);
    this.lastKey = key;
    for (const k of [key, "any"]) for (const h of this.hats.get(`key:${k}`) ?? []) for (const me of this.instances(h)) if (!h.running.get(me)) void this.spawn(h, me);
  };
  onKeyUp = (e) => {
    const key = keyName(e);
    this.keysDown.delete(key);
    this.lastKeyUp = key;
    for (const k of [key, "any"]) for (const h of this.hats.get(`keyup:${k}`) ?? []) for (const me of this.instances(h)) void this.spawn(h, me);
  };
  listen() {
    if (this.listening || typeof addEventListener !== "function") return;
    this.listening = true;
    addEventListener("keydown", this.onKeyDown);
    addEventListener("keyup", this.onKeyUp);
  }
  unlisten() {
    if (!this.listening) return;
    this.listening = false;
    removeEventListener("keydown", this.onKeyDown);
    removeEventListener("keyup", this.onKeyUp);
  }
  // ------------------------------------------------------------ actors
  actor(name, vars = {}, threadId) {
    let a = this.actors.get(name);
    if (!a) this.actors.set(name, a = new Actor(this, name));
    Object.assign(a, vars);
    if (threadId) a.$tid = String(threadId).trim();
    return a;
  }
  /** An actor by name (the original, not a subactor). */
  actorNamed(name) {
    return this.actors.get(name);
  }
  /** An actor and its subactors. */
  instancesOf(name) {
    const a = this.actors.get(name);
    return a ? [a, ...a.$clones] : [];
  }
  /** A new subactor of `from` (its original keeps the list): a copy of its variables, look, sounds and pen. */
  cloneOf(from) {
    if (this.stopped || this.cloneCount >= MAX_CLONES) return null;
    const original = from.$from ?? from;
    const c = new Actor(this, original.name);
    for (const [k, v4] of Object.entries(from)) {
      if (k.startsWith("$") || k === "name" || k === "nova") continue;
      try {
        c[k] = typeof v4 === "object" && v4 !== null ? structuredClone(v4) : v4;
      } catch {
        c[k] = v4;
      }
    }
    c.$from = original;
    const used = new Set([...original.$clones].map((x) => x.$num));
    let n = 1;
    while (used.has(n)) n++;
    c.$num = n;
    original.$lastClone = n;
    c.$costumeInfo = original.$costumeInfo;
    c.$soundSpeed = from.$soundSpeed;
    c.$printing = { ...from.$printing };
    c.$data = from.$data;
    c.$costumes = original.$costumes;
    c.$sounds = original.$sounds;
    c.$look = { ...from.$look, effects: { ...from.$look.effects } };
    c.$pen = { ...from.$pen };
    c.$fx = { ...from.$fx };
    c.$draggable = from.$draggable;
    c.$tid = original.$tid;
    if (this.host.stage && from.$id !== null) c.$id = this.host.stage.create(original.name, c.$look, from.$id);
    original.$clones.add(c);
    this.cloneCount++;
    for (const h of this.hats.get("clone") ?? []) if (h.me === original) void this.spawn(h, c);
    return c;
  }
  /** @internal A subactor goes: off the stage, its scripts end at their next step. */
  removeClone(c) {
    if (c.$dead || !c.$from) return;
    c.$dead = true;
    c.stopSounds();
    if (c.$id !== null) {
      this.host.stage?.bubble(c.$id, null, "");
      this.host.stage?.destroy(c.$id);
      c.$id = null;
    }
    c.$from.$clones.delete(c);
    this.cloneCount--;
  }
  /** Where the mouse is on the stage, and whether it's down. */
  mouse() {
    return this.host.stage?.mouse() ?? { x: 0, y: 0, down: false };
  }
  keyPressed(key) {
    const k = String(key).toLowerCase();
    return k === "any" ? this.keysDown.size > 0 : this.keysDown.has(k);
  }
  /** A click on the stage (the Runner tells it): the actor there's "when this actor clicked", or the Stage's. */
  click(x, y) {
    if (this.stopped) return null;
    const id = this.host.stage?.pick(x, y) ?? null;
    const who = id === null ? null : [...this.actors.values()].flatMap((a) => [a, ...a.$clones]).find((a) => a.$id === id) ?? null;
    if (who) {
      for (const h of this.hats.get("click") ?? []) if (h.me === (who.$from ?? who)) void this.spawn(h, who);
    } else for (const h of this.hats.get("stage-click") ?? []) void this.spawn(h, void 0);
    return who;
  }
  /** The actor at a point that can be dragged (by the person playing), if any. */
  draggableAt(x, y) {
    const id = this.host.stage?.pick(x, y) ?? null;
    if (id === null) return null;
    return [...this.actors.values()].flatMap((a) => [a, ...a.$clones]).find((a) => a.$id === id && a.$draggable) ?? null;
  }
  // backdrops
  /** Switch the backdrop; "when backdrop switches to" scripts start (the promise: when they've all finished). */
  switchBackdrop(v4) {
    this.stage.switchCostume(v4);
    this.host.stage?.backdrop(this.stage.$look.costume);
    const runs = [];
    for (const h of this.hats.get(`backdrop:${this.stage.costumeName}`) ?? []) for (const me of this.instances(h)) runs.push(this.spawn(h, me));
    return Promise.all(runs).then(() => {
    });
  }
  async switchBackdropAndWait(v4) {
    await this.switchBackdrop(v4);
    if (this.stopped) throw STOP;
  }
  /** Each frame: draggable actors follow the pointer while held (the Runner tells it). */
  dragging = null;
  startDrag(a, x, y) {
    this.dragging = { actor: a, dx: a.x - x, dy: a.y - y };
  }
  endDrag() {
    this.dragging = null;
  }
  hitKeys = /* @__PURE__ */ new Set();
  hitNow = /* @__PURE__ */ new Set();
  lastKey = "";
  lastKeyUp = "";
  wasDown = false;
  clickedNow = false;
  frameTimes = [];
  afterFrame() {
    this.hitNow = this.hitKeys;
    this.hitKeys = /* @__PURE__ */ new Set();
    const down = this.mouse().down;
    this.clickedNow = down && !this.wasDown;
    this.wasDown = down;
    const now = performance.now();
    this.frameTimes.push(now);
    while (this.frameTimes.length && now - this.frameTimes[0] > 1e3) this.frameTimes.shift();
    const d = this.dragging;
    if (d && !d.actor.$dead) {
      const m = this.mouse();
      try {
        d.actor.goToFront();
        d.actor.setXY(m.x + d.dx, m.y + d.dy);
      } catch {
      }
    }
  }
  // ------------------------------------------------------------ input and output
  async ask(question) {
    if (this.stopped) throw STOP;
    const answer2 = await new Promise((resolve, reject) => {
      const w = { reject };
      this.pending.add(w);
      this.host.ask(String(question ?? "")).then((a) => {
        this.pending.delete(w);
        resolve(a);
      }, reject);
    });
    this.lastAnswer = answer2;
  }
  answer() {
    return this.lastAnswer;
  }
  timer() {
    return this.timerIsPaused ? this.timerHeld : (performance.now() - this.timerStart) / 1e3;
  }
  resetTimer() {
    this.timerStart = performance.now();
  }
  deltaTime() {
    return this.dt;
  }
  restart() {
    this.host.restart();
    throw STOP;
  }
  // ------------------------------------------------------------ saved data (kept on this computer)
  store() {
    try {
      return JSON.parse(localStorage.getItem(this.host.storageKey) ?? "{}") ?? {};
    } catch {
      return {};
    }
  }
  keep(data2) {
    try {
      localStorage.setItem(this.host.storageKey, JSON.stringify(data2));
    } catch {
    }
  }
  save(key, value) {
    const d = this.store();
    d[String(key)] = toSaved(value);
    this.keep(d);
  }
  load(key) {
    return fromSaved(this.store()[String(key)]);
  }
  isSaved(key) {
    return String(key) in this.store();
  }
  savedNames() {
    return Object.keys(this.store());
  }
  forget(key) {
    const d = this.store();
    delete d[String(key)];
    this.keep(d);
  }
  forgetAll() {
    this.keep({});
  }
  // ------------------------------------------------------------ named timers (shared by every file and actor)
  timerOf(name) {
    const k = String(name);
    let t = this.namedTimers.get(k);
    if (!t) this.namedTimers.set(k, t = { start: performance.now(), held: 0, running: false });
    return t;
  }
  namedValue(name) {
    const t = this.namedTimers.get(String(name));
    return t ? t.running ? t.held + (performance.now() - t.start) / 1e3 : t.held : 0;
  }
  namedStart(name) {
    const t = this.timerOf(name);
    t.start = performance.now();
    t.held = 0;
    t.running = true;
  }
  namedPause(name) {
    const t = this.timerOf(name);
    if (t.running) {
      t.held = this.namedValue(name);
      t.running = false;
    }
  }
  namedResume(name) {
    const t = this.timerOf(name);
    if (!t.running) {
      t.start = performance.now();
      t.running = true;
    }
  }
  namedSet(name, secs) {
    const t = this.timerOf(name);
    t.held = Number(secs) || 0;
    t.start = performance.now();
  }
  namedReset(name) {
    this.namedSet(name, 0);
  }
  namedDelete(name) {
    this.namedTimers.delete(String(name));
  }
  // ------------------------------------------------------------ ThreadIDs (an actor's, and its subactors')
  isPaused(id) {
    const k = String(id ?? "").trim();
    return k !== "" && this.pausedIds.has(k);
  }
  pauseId(id) {
    const k = String(id ?? "").trim();
    if (k) this.pausedIds.add(k);
  }
  resumeId(id) {
    this.pausedIds.delete(String(id ?? "").trim());
  }
  /** Every script of the actors with this ID ends (at its next wait). */
  stopId(id) {
    const k = String(id ?? "").trim();
    for (const a of this.actors.values()) if (a.$tid === k) for (const x of [a, ...a.$clones]) x.$stopGen++;
  }
  /** Start a function as a script of its own (the game goes on); its ThreadID, if given, is only remembered. */
  threadStart(fn) {
    void this.spawn({ fn, module: this.module, running: /* @__PURE__ */ new Map() }, void 0);
  }
  // ------------------------------------------------------------ actor extras (by name; '_myself_' is the caller)
  named(name, me) {
    const n = String(name);
    return n === "_myself_" ? me ? me.$from ?? me : void 0 : n === "_stage_" ? this.stage : this.actorNamed(n);
  }
  cloneNum(name, n, me) {
    const a = this.named(name, me);
    const k = Math.round(Number(n));
    return k === 0 ? a : [...a?.$clones ?? []].find((c) => c.$num === k);
  }
  /** The thing an actor's property or variable is called in code ("x position", or a variable's own name). */
  prop(a, key) {
    return a ? a.propertyOf(key) : "";
  }
  actorApi() {
    const self = this;
    return {
      /** Who "as [actor] do" runs for: that actor and its subactors (myself: just me). */
      instancesFor: (name, me) => name === "_myself_" ? me ? [me] : [] : (() => {
        const a = self.named(name, me);
        return a ? [a, ...a.$clones] : [];
      })(),
      cloneAt: (name, x, y, me) => {
        const a = self.named(name, me);
        const c = a ? self.cloneOf(me && (me.$from ?? me) === a ? me : a) : null;
        c?.setXY(x, y);
      },
      cloneWithData: (name, data2, me) => {
        const a = self.named(name, me);
        if (!a) return;
        const from = me && (me.$from ?? me) === a ? me : a;
        const keep = from.$data;
        from.$data = data2;
        try {
          self.cloneOf(from);
        } finally {
          from.$data = keep;
        }
      },
      cloneCount: (name, me) => self.named(name, me)?.$clones.size ?? 0,
      cloneExists: (name, n, me) => !!self.cloneNum(name, n, me),
      cloneNumbers: (name, me) => [...self.named(name, me)?.$clones ?? []].map((c) => c.$num).sort((a, b) => a - b),
      lastClone: (name, me) => self.named(name, me)?.$lastClone ?? 0,
      cloneProp: (name, n, key, me) => self.prop(self.cloneNum(name, n, me), key),
      cloneSet: (name, n, key, v4, me) => {
        const c = self.cloneNum(name, n, me);
        if (c) c[key] = v4;
      },
      cloneChange: (name, n, key, by, me) => {
        const c = self.cloneNum(name, n, me);
        if (c) c[key] = (Number(c[key]) || 0) + (Number(by) || 0);
      },
      deleteCloneNum: (name, n, me) => {
        const c = self.cloneNum(name, n, me);
        if (c && c.$from) {
          self.removeClone(c);
          if (c === me) throw STOP;
        }
      },
      deleteClones: (name, me) => {
        const a = self.named(name, me);
        for (const c of [...a?.$clones ?? []]) self.removeClone(c);
        if (me?.$dead) throw STOP;
      },
      nearestClone: (name, x, y, me) => {
        let best = null, d = Infinity;
        for (const c of self.named(name, me)?.$clones ?? []) {
          const k = c.distanceXY(x, y);
          if (k < d) {
            d = k;
            best = c;
          }
        }
        return best ? best.$num : "";
      },
      /** A message only that actor (and its subactors) hears; to one subactor: its number. */
      tell: (name, msg, me, num4) => {
        void self.tellOnly(self.named(name, me), String(msg), num4);
      },
      tellAndWait: async (name, msg, me) => {
        await self.tellOnly(self.named(name, me), String(msg));
        if (self.stopped) throw STOP;
      },
      stopActor: (name, me) => {
        const a = self.named(name, me);
        for (const x of a ? [a, ...a.$clones] : []) x.$stopGen++;
        if (me && a && (me.$from ?? me) === a) throw STOP;
      },
      setOf: (key, name, v4, me) => {
        const a = self.named(name, me);
        if (!a) return;
        if (key === "x position") a.x = Number(v4) || 0;
        else if (key === "y position") a.y = Number(v4) || 0;
        else if (key === "direction") a.direction = Number(v4) || 0;
        else if (key === "size") a.size = Number(v4) || 0;
        else if (key === "costume") a.switchCostume(v4);
        else a[key] = v4;
      },
      actorTouching: (x, y, me) => {
        const as = self.named(x, me), bs = self.named(y, me);
        const host = self.host.stage;
        if (!as || !bs || !host) return false;
        const others = [bs, ...bs.$clones].filter((o) => o.$id !== null && o.$look.visible).map((o) => o.$id);
        return [as, ...as.$clones].some((a) => a.$id !== null && a.$look.visible && host.touching(a.$id, others.filter((o) => o !== a.$id)));
      },
      actorVisible: (name, me) => {
        const a = name === "_myself_" ? me : self.named(name, me);
        return !!a?.visible;
      },
      showActor: (name, me) => {
        if (name === "_myself_" && me) {
          me.show();
          return;
        }
        const a = self.named(name, me);
        for (const x of a ? [a, ...a.$clones] : []) x.show();
      },
      hideActor: (name, me) => {
        if (name === "_myself_" && me) {
          me.hide();
          return;
        }
        const a = self.named(name, me);
        for (const x of a ? [a, ...a.$clones] : []) x.hide();
      },
      layerOfActor: (name, me) => (name === "_myself_" ? me : self.named(name, me))?.layer ?? 0,
      colourAt: (x, y) => self.host.stage?.colourAt?.(Number(x) || 0, Number(y) || 0) ?? "#ffffff",
      keyHit: (k) => {
        const key = String(k).toLowerCase();
        return key === "any" ? self.hitNow.size > 0 : self.hitNow.has(key);
      },
      keysHeld: () => [...self.keysDown],
      lastKey: () => self.lastKey,
      lastKeyReleased: () => self.lastKeyUp,
      mouseClicked: () => self.clickedNow,
      fps: () => self.host.stage?.fps?.() ?? self.frameTimes.length,
      pauseTimer: () => {
        if (!self.timerIsPaused) {
          self.timerHeld = self.timer();
          self.timerIsPaused = true;
        }
      },
      resumeTimer: () => {
        if (self.timerIsPaused) {
          self.timerStart = performance.now() - self.timerHeld * 1e3;
          self.timerIsPaused = false;
          self.timerHeld = 0;
        }
      },
      setTimer: (v4) => {
        const secs = Number(v4) || 0;
        if (self.timerIsPaused) self.timerHeld = secs;
        else self.timerStart = performance.now() - secs * 1e3;
      },
      projectVolume: () => self.volumeAll,
      setProjectVolume: (v4) => {
        self.volumeAll = Math.max(0, Math.min(100, Number(v4) || 0));
        self.host.stage?.masterVolume?.(self.volumeAll);
      },
      pauseAllSounds: () => {
        for (const a of self.everyone()) for (const p of a.$playing) p.pause?.();
      },
      resumeAllSounds: () => {
        for (const a of self.everyone()) for (const p of a.$playing) p.resume?.();
      },
      stageEffect: (effect, v4) => self.host.stage?.stageEffect?.(String(effect), Number(v4) || 0),
      clearStageEffects: () => self.host.stage?.stageEffect?.(null)
    };
  }
  volumeAll = 100;
  timerHeld = 0;
  timerIsPaused = false;
  everyone() {
    return [this.stage, ...[...this.actors.values()].flatMap((a) => [a, ...a.$clones])];
  }
  tellOnly(a, key, num4) {
    if (!a) return Promise.resolve();
    const original = a.$from ?? a;
    const who = (me) => !!me && (num4 === void 0 || me.$num === Math.round(Number(num4)));
    const runs = [];
    for (const h of this.hats.get(`message:${key}`) ?? []) if (h.me === original) {
      for (const me of this.instances(h)) if (who(me)) runs.push(this.spawn(h, me));
    }
    for (const h of this.hats.get("any-message") ?? []) if (h.me === original) {
      for (const me of this.instances(h)) if (who(me)) runs.push(this.spawn(h, me, "", key));
    }
    this.lastMessage = key;
    return Promise.all(runs).then(() => {
    });
  }
  // ------------------------------------------------------------ debugging
  debugCount(name) {
    const k = String(name);
    const n = (this.counts.get(k) ?? 0) + 1;
    this.counts.set(k, n);
    console.log(`${k}: ${n}`);
  }
  debugTimerStart(name) {
    this.stopwatches.set(String(name), performance.now());
  }
  debugTimerEnd(name) {
    const k = String(name);
    const t = this.stopwatches.get(k);
    if (t === void 0) return;
    this.stopwatches.delete(k);
    console.log(`${k}: ${Math.round((performance.now() - t) * 100) / 100} ms`);
  }
  /** True only as a condition goes from false to true (`id`: which block, for each actor). */
  becameTrue(id, value, me) {
    const k = `${id}|${me ? me.name + (me.$from ? `#${[...me.$from.$clones].indexOf(me)}` : "") : ""}`;
    const was = this.edges.get(k) ?? false;
    this.edges.set(k, !!value);
    return !!value && !was;
  }
  /** Everything code gets (`const { wait, … } = $nova`, or nova.js's exports). */
  api() {
    const self = this;
    const on = (kind) => (fn) => self.hat(kind, fn);
    return {
      setShared: (vars) => Object.assign(self.shared, vars),
      actor: (name, vars, threadId) => self.actor(name, vars, threadId),
      stage: self.stage,
      onStageClick: (fn) => self.hat("stage-click", fn),
      onBackdrop: (name, fn) => self.hat(`backdrop:${name}`, fn),
      switchBackdrop: (v4) => {
        void self.switchBackdrop(v4);
      },
      switchBackdropAndWait: (v4) => self.switchBackdropAndWait(v4),
      nextBackdrop: () => {
        void self.switchBackdrop("next costume");
      },
      backdropNumber: () => self.stage.costumeNumber,
      backdropName: () => self.stage.costumeName,
      keyPressed: (k) => self.keyPressed(k),
      onKeyUp: (key, fn) => self.hat(`keyup:${key}`, fn),
      watch: (mode, test, fn) => self.watch(mode, test, fn),
      messageName: () => self.lastMessage,
      timerValue: (n) => self.namedValue(n),
      timerStart: (n) => self.namedStart(n),
      timerPause: (n) => self.namedPause(n),
      timerResume: (n) => self.namedResume(n),
      timerSet: (n, v4) => self.namedSet(n, v4),
      timerReset: (n) => self.namedReset(n),
      timerDelete: (n) => self.namedDelete(n),
      isPaused: (id) => self.isPaused(id),
      pauseId: (id) => self.pauseId(id),
      resumeId: (id) => self.resumeId(id),
      stopId: (id) => self.stopId(id),
      threadStart: (fn) => self.threadStart(fn),
      debugCount: (n) => self.debugCount(n),
      debugTimerStart: (n) => self.debugTimerStart(n),
      debugTimerEnd: (n) => self.debugTimerEnd(n),
      debugRunning: () => self.threads,
      becameTrue: (id, v4, me) => self.becameTrue(id, v4, me),
      daysSince2000: () => (Date.now() - Date.UTC(2e3, 0, 1)) / 864e5,
      ...self.actorApi(),
      mouseX: () => self.mouse().x,
      mouseY: () => self.mouse().y,
      mouseDown: () => self.mouse().down,
      stopAllSounds: () => {
        for (const a of self.actors.values()) for (const x of [a, ...a.$clones]) x.stopSounds();
        self.stage.stopSounds();
      },
      penClear: () => self.stageHost?.penClear(),
      cloneOf: (name) => {
        const a = self.actorNamed(String(name));
        return a ? self.cloneOf(a) : null;
      },
      propertyOf: (prop, name) => {
        const n = String(name);
        if (n === "_stage_" || n === "Stage") return prop === "volume" ? self.stage.volume : prop === "backdrop #" ? self.stage.costumeNumber : prop === "backdrop name" ? self.stage.costumeName : self.shared[String(prop)];
        return self.actorNamed(n)?.propertyOf(prop) ?? 0;
      },
      onStart: on("start"),
      onStop: on("stop"),
      onKey: (key, fn) => self.hat(`key:${key}`, fn),
      onMessage: (name, fn) => self.hat(`message:${name}`, fn),
      onAnyMessage: on("any-message"),
      every: (seconds, fn) => self.every(seconds, fn),
      wait: (s, me) => self.wait(s, me),
      waitUntil: (t, s, me) => self.waitUntil(t, s, me),
      frame: (me) => self.frame(me),
      breathe: (me) => self.breathe(me),
      passStop: (e) => self.passStop(e),
      stopAll: () => self.stopAll(),
      restart: () => self.restart(),
      program: { stopOthers() {
      } },
      broadcast: (n, d) => {
        void self.broadcast(n, d);
      },
      broadcastAndWait: (n, d) => self.broadcastAndWait(n, d),
      ask: (q) => self.ask(q),
      answer: () => self.answer(),
      timer: () => self.timer(),
      resetTimer: () => self.resetTimer(),
      deltaTime: () => self.deltaTime(),
      save: (k, v4) => self.save(k, v4),
      load: (k) => self.load(k),
      isSaved: (k) => self.isSaved(k),
      savedNames: () => self.savedNames(),
      forget: (k) => self.forget(k),
      forgetAll: () => self.forgetAll(),
      ...HELPERS2,
      shared: self.shared
    };
  }
};
function keyName(e) {
  const k = e.key;
  if (k === " ") return "space";
  if (k.startsWith("Arrow")) return `${k.slice(5).toLowerCase()} arrow`;
  if (k === "Enter") return "enter";
  return k.length === 1 ? k.toLowerCase() : k.toLowerCase();
}
function toSaved(v4) {
  if (v4 instanceof Set) return { $set: [...v4].map(toSaved) };
  if (Array.isArray(v4)) return v4.map(toSaved);
  if (v4 && typeof v4 === "object") return Object.fromEntries(Object.entries(v4).map(([k, x]) => [k, toSaved(x)]));
  return v4;
}
function fromSaved(v4) {
  if (Array.isArray(v4)) return v4.map(fromSaved);
  if (v4 && typeof v4 === "object") {
    const o = v4;
    if (Array.isArray(o.$set) && Object.keys(o).length === 1) return new Set(o.$set.map(fromSaved));
    return Object.fromEntries(Object.entries(o).map(([k, x]) => [k, fromSaved(x)]));
  }
  return v4;
}
var MONTHS = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"];
var WEEKDAYS = ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"];
var pad2 = (n) => String(n).padStart(2, "0");
var DAY_MS = 864e5;
var UNIT_MS = { days: DAY_MS, hours: 36e5, minutes: 6e4, seconds: 1e3 };
function toDate(x) {
  if (typeof x === "number") return Number.isFinite(x) ? new Date(Math.round(x)) : null;
  if (x instanceof Date) return x;
  const t = String(x ?? "").trim();
  if (/^-?\d+(\.\d+)?$/.test(t)) return new Date(Math.round(Number(t)));
  const m = /^(\d{4})-(\d{2})-(\d{2})(?:[ T](\d{2}):(\d{2})(?::(\d{2}))?)?$/i.exec(t);
  if (!m) return null;
  const [y, mo, d, h, mi, s] = [m[1], m[2], m[3], m[4] ?? "0", m[5] ?? "0", m[6] ?? "0"].map(Number);
  const date = new Date(y, mo - 1, d, h, mi, s);
  return date.getFullYear() === y && date.getMonth() === mo - 1 && date.getDate() === d && h < 24 && mi < 60 && s < 60 ? date : null;
}
var isoDate = (d) => `${d.getFullYear()}-${pad2(d.getMonth() + 1)}-${pad2(d.getDate())}`;
var isoTime = (d) => `${pad2(d.getHours())}:${pad2(d.getMinutes())}:${pad2(d.getSeconds())}`;
var dayNumber = (d) => Math.round(Date.UTC(d.getFullYear(), d.getMonth(), d.getDate()) / DAY_MS);
var DATES = {
  today: () => isoDate(/* @__PURE__ */ new Date()),
  timeNow: () => isoTime(/* @__PURE__ */ new Date()),
  isDate: (x) => toDate(x) !== null,
  timestampOf: (x) => toDate(x)?.getTime() ?? null,
  daysBetween: (a, b) => {
    const x = toDate(a), y = toDate(b);
    return x && y ? dayNumber(y) - dayNumber(x) : null;
  },
  /** From now until a date: days are calendar days, the rest whole ones (towards 0). Below 0 if it's passed. */
  timeUntil: (x, unit2 = "days") => {
    const d = toDate(x);
    if (!d) return null;
    if (unit2 === "days") return dayNumber(d) - dayNumber(/* @__PURE__ */ new Date());
    return Math.trunc((d.getTime() - Date.now()) / (UNIT_MS[unit2] ?? DAY_MS));
  },
  datePlus: (x, n, unit2 = "days") => {
    const d = toDate(x);
    if (!d) return null;
    const r = new Date(d.getTime() + Number(n) * (UNIT_MS[unit2] ?? DAY_MS));
    return isoTime(r) === "00:00:00" ? isoDate(r) : `${isoDate(r)} ${isoTime(r)}`;
  },
  dateOf: (x, part) => {
    const d = toDate(x);
    if (!d) return null;
    switch (part) {
      case "year":
        return d.getFullYear();
      case "month":
        return d.getMonth() + 1;
      case "day":
        return d.getDate();
      case "weekday":
        return d.getDay() + 1;
      case "hour":
        return d.getHours();
      case "minute":
        return d.getMinutes();
      case "second":
        return d.getSeconds();
      case "weekday name":
        return WEEKDAYS[d.getDay()];
      case "month name":
        return MONTHS[d.getMonth()];
    }
    return null;
  },
  formatDate: (x, style = "iso") => {
    const d = toDate(x);
    if (!d) return null;
    const day = d.getDate(), month = MONTHS[d.getMonth()], y = d.getFullYear(), mm = pad2(d.getMonth() + 1);
    switch (style) {
      case "dmy long":
        return `${day} ${month} ${y}`;
      case "mdy long":
        return `${month} ${day}, ${y}`;
      case "mdy short":
        return `${month.slice(0, 3)} ${day}, ${y}`;
      case "dmy":
        return `${pad2(day)}/${mm}/${y}`;
      case "mdy":
        return `${mm}/${pad2(day)}/${y}`;
      case "weekday long":
        return `${WEEKDAYS[d.getDay()]}, ${day} ${month} ${y}`;
      case "iso time":
        return `${isoDate(d)} ${isoTime(d)}`;
      case "hh:mm":
        return `${pad2(d.getHours())}:${pad2(d.getMinutes())}`;
      case "h:mm am/pm":
        return `${d.getHours() % 12 || 12}:${pad2(d.getMinutes())} ${d.getHours() < 12 ? "am" : "pm"}`;
    }
    return isoDate(d);
  },
  daysInMonth: (month, year) => new Date(year, month, 0).getDate(),
  /** 3725 → 1:02:05 */
  hms: (secs) => {
    const s = Math.floor(Math.abs(secs));
    return `${Math.floor(s / 3600)}:${pad2(Math.floor(s % 3600 / 60))}:${pad2(s % 60)}`;
  }
};
var HELPERS2 = {
  ...DATES,
  noise,
  noise2,
  noise3,
  fractalNoise,
  ease,
  tween,
  seededRandom,
  textBetween,
  textCase,
  encodeText,
  decodeText,
  textDelete,
  textInsert,
  formatNumber,
  textToNumbers,
  numbersToText,
  rgb,
  colourChannel,
  blend,
  circlesTouch,
  inBox,
  clock,
  toward,
  directionTo,
  turnBetween,
  rotl: rotl2,
  rotr: rotr2,
  reflect,
  ...CRYPTO3,
  words: (t) => String(t).split(/\s+/).filter(Boolean),
  radians: (deg) => deg * Math.PI / 180,
  degrees: (rad) => rad * 180 / Math.PI,
  roundTo: (x, places) => {
    const f = 10 ** places;
    return Math.round(x * f) / f;
  },
  wrap: (x, lo, hi) => {
    const r = hi - lo;
    return r === 0 ? lo : ((x - lo) % r + r) % r + lo;
  },
  lerp: (a, b, t) => a + (b - a) * t,
  mapRange: (x, a, b, c, d) => b === a ? c : c + (x - a) * (d - c) / (b - a),
  isPrime: (n) => {
    if (!Number.isInteger(n) || n < 2) return false;
    for (let i = 2; i * i <= n; i++) if (n % i === 0) return false;
    return true;
  },
  factorial: (n) => {
    let r = 1;
    for (let i = 2; i <= n; i++) r *= i;
    return r;
  },
  gcd: (a, b) => {
    a = Math.abs(a);
    b = Math.abs(b);
    while (b) [a, b] = [b, a % b];
    return a;
  },
  lcm: (a, b) => {
    if (!a || !b) return 0;
    let x = Math.abs(a), y = Math.abs(b);
    while (y) [x, y] = [y, x % y];
    return Math.abs(a * b) / x;
  },
  /** A random number from a to b: a whole one if both are whole (like Scratch). */
  random: (a, b) => {
    const lo = Math.min(a, b), hi = Math.max(a, b);
    return Number.isInteger(a) && Number.isInteger(b) ? lo + Math.floor(Math.random() * (hi - lo + 1)) : lo + Math.random() * (hi - lo);
  },
  countOf: (part, text2) => part === "" ? 0 : String(text2).split(String(part)).length - 1,
  capitalize: (t) => String(t).replace(/(^|\s)(\S)/g, (_, s, c) => s + c.toUpperCase()),
  sliceStep: (a, start, stop, step) => {
    const out2 = [];
    if (step > 0) for (let i = start; i < stop; i += step) out2.push(a[i]);
    else if (step < 0) for (let i = start; i > stop; i += step) out2.push(a[i]);
    return out2;
  },
  indexesOf: (a, item) => a.flatMap((x, i) => x === item ? [i] : []),
  changeKey: (d, key, by) => ({ ...d, [key]: (d[key] ?? 0) + by }),
  withoutKey: (d, key) => {
    const c = { ...d };
    delete c[key];
    return c;
  },
  renameKey: (d, from, to) => Object.fromEntries(Object.entries(d).map(([k, v4]) => [k === from ? to : k, v4])),
  swapKeysAndValues: (d) => Object.fromEntries(Object.entries(d).map(([k, v4]) => [String(v4), k])),
  isDict: (d) => !!d && typeof d === "object" && !Array.isArray(d) && !(d instanceof Set),
  withoutItem: (s, item) => {
    const c = new Set(s);
    c.delete(item);
    return c;
  }
};
function show(v4, top = true) {
  if (typeof v4 === "string") return top ? v4 : JSON.stringify(v4);
  if (v4 === void 0) return "undefined";
  if (v4 === null) return "null";
  if (typeof v4 === "number" || typeof v4 === "boolean" || typeof v4 === "bigint") return String(v4);
  if (v4 instanceof Set) return `Set {${[...v4].map((x) => show(x, false)).join(", ")}}`;
  if (Array.isArray(v4)) return `[${v4.map((x) => show(x, false)).join(", ")}]`;
  if (v4 instanceof Error) return `${v4.name}: ${v4.message}`;
  if (typeof v4 === "function") return `function ${v4.name || ""}`.trim();
  if (typeof v4 === "object") {
    if (v4 instanceof Actor) return `actor ${v4.name}`;
    const entries = Object.entries(v4);
    return entries.length ? `{ ${entries.map(([k, x]) => `${/^[A-Za-z_$][\w$]*$/.test(k) ? k : JSON.stringify(k)}: ${show(x, false)}`).join(", ")} }` : "{}";
  }
  return String(v4);
}

// editor/src/runner-stage.ts
var bytesOf = (b64) => Uint8Array.from(atob(b64), (c) => c.charCodeAt(0));
async function fileBytes(files, key) {
  const v4 = files[key];
  if (!v4) return null;
  if (v4.startsWith("url:")) {
    const r = await fetch(v4.slice(4));
    return r.ok ? new Uint8Array(await r.arrayBuffer()) : null;
  }
  return bytesOf(v4);
}
var RunnerStage = class {
  width;
  height;
  renderer;
  skins = /* @__PURE__ */ new Map();
  actorOf = /* @__PURE__ */ new Map();
  backdropId;
  penSkin;
  penDrawable;
  bubbles = /* @__PURE__ */ new Map();
  buffers = /* @__PURE__ */ new Map();
  audio = null;
  pointer = { x: 0, y: 0, down: false };
  canvas;
  master = null;
  filters = /* @__PURE__ */ new Map();
  frames = [];
  constructor(canvas, scene) {
    this.canvas = canvas;
    this.width = scene.width;
    this.height = scene.height;
    const W = this.width / 2, H = this.height / 2;
    this.renderer = new ScratchRender(canvas, -W, W, -H, H);
    this.renderer.setLayerGroupOrdering(["background", "pen", "sprite"]);
    this.backdropId = this.renderer.createDrawable("background");
    this.penSkin = this.renderer.createPenSkin();
    this.penDrawable = this.renderer.createDrawable("pen");
    this.renderer.updateDrawableSkinId(this.penDrawable, this.penSkin);
    this.fit();
    const at = (e) => {
      const r = canvas.getBoundingClientRect();
      this.pointer.x = Math.round(((e.clientX - r.left) / r.width - 0.5) * this.width);
      this.pointer.y = Math.round((0.5 - (e.clientY - r.top) / r.height) * this.height);
    };
    addEventListener("pointermove", at);
    canvas.addEventListener("pointerdown", (e) => {
      at(e);
      this.pointer.down = true;
    });
    addEventListener("pointerup", () => {
      this.pointer.down = false;
    });
    const loop = () => {
      this.renderer.draw();
      const now = performance.now();
      this.frames.push(now);
      while (this.frames.length && now - this.frames[0] > 1e3) this.frames.shift();
      requestAnimationFrame(loop);
    };
    requestAnimationFrame(loop);
  }
  /** As big as fits in the box it's in, the stage's shape, drawn sharp on any screen. */
  fit() {
    const box = this.canvas.parentElement;
    if (!box) return;
    const cs = getComputedStyle(box);
    const bw = box.clientWidth - parseFloat(cs.paddingLeft) - parseFloat(cs.paddingRight);
    const bh = box.clientHeight - parseFloat(cs.paddingTop) - parseFloat(cs.paddingBottom);
    const k = Math.min(bw / this.width, bh / this.height);
    if (!(k > 0)) return;
    const w = Math.floor(this.width * k), h = Math.floor(this.height * k);
    this.canvas.style.width = `${w}px`;
    this.canvas.style.height = `${h}px`;
    this.renderer.resize(w, h);
  }
  /** Every costume's picture, made into the renderer's skins (bitmaps load first). */
  async load(assets) {
    for (const [actor2, list] of Object.entries(assets.costumes)) {
      const ids = [];
      for (const c of list) {
        try {
          const data2 = await fileBytes(assets.files, c.asset);
          if (c.format === "svg") {
            ids.push(this.renderer.createSVGSkin(data2 ? new TextDecoder().decode(data2) : '<svg xmlns="http://www.w3.org/2000/svg"/>', [c.rotationCenterX, c.rotationCenterY]));
          } else {
            const blob = new Blob([data2 ?? new Uint8Array()], { type: c.format === "jpg" ? "image/jpeg" : `image/${c.format}` });
            const img = await createImageBitmap(blob);
            const res = c.bitmapResolution || 1;
            ids.push(this.renderer.createBitmapSkin(img, res, [c.rotationCenterX / res, c.rotationCenterY / res]));
          }
        } catch {
          ids.push(this.renderer.createSVGSkin('<svg xmlns="http://www.w3.org/2000/svg"/>', [0, 0]));
        }
      }
      this.skins.set(actor2, ids);
    }
    this.audio ??= new AudioContext();
    for (const [actor2, list] of Object.entries(assets.sounds)) {
      const bufs = await Promise.all(list.map(async (snd) => {
        try {
          const data2 = await fileBytes(assets.files, snd.asset);
          return data2 ? await this.audio.decodeAudioData(data2.slice().buffer) : null;
        } catch {
          return null;
        }
      }));
      this.buffers.set(actor2, bufs);
    }
  }
  // ------------------------------------------------------------ drawing actors
  create(actor2, look, behind) {
    const id = this.renderer.createDrawable("sprite");
    this.actorOf.set(id, actor2);
    this.update(id, look);
    if (behind !== void 0) {
      const at = this.renderer.setDrawableOrder(behind, 0, "sprite", true);
      this.renderer.setDrawableOrder(id, at, "sprite");
    }
    return id;
  }
  update(id, l) {
    const r = this.renderer;
    const skins = this.skins.get(this.actorOf.get(id) ?? "") ?? [];
    const skin = skins[l.costume];
    if (skin !== void 0) r.updateDrawableSkinId(id, skin);
    r.updateDrawablePosition(id, [l.x, l.y]);
    const flip = l.rotationStyle === "left-right" && l.direction < 0;
    const dir = l.rotationStyle === "all around" ? l.direction : 90;
    const sx = (l.stretchX ?? 100) / 100, sy = (l.stretchY ?? 100) / 100;
    r.updateDrawableDirectionScale(id, dir, [l.size * sx * (flip ? -1 : 1), l.size * sy]);
    r.updateDrawableVisible(id, l.visible);
    for (const e of EFFECTS) r.updateDrawableEffect(id, e, l.effects[e] ?? 0);
  }
  destroy(id) {
    this.bubble(id, null, "");
    this.renderer.destroyDrawable(id, "sprite");
    this.actorOf.delete(id);
  }
  order(id, how) {
    if (how === "front") this.renderer.setDrawableOrder(id, Infinity, "sprite");
    else if (how === "back") this.renderer.setDrawableOrder(id, -Infinity, "sprite", false);
    else this.renderer.setDrawableOrder(id, how, "sprite", true);
  }
  bounds(id) {
    const b = this.renderer.getBounds(id);
    return b ? { left: b.left, right: b.right, top: b.top, bottom: b.bottom } : null;
  }
  touching(id, others) {
    return this.renderer.isTouchingDrawables(id, others);
  }
  /** Stage steps → where that is on the canvas (the renderer's picking is in canvas pixels). */
  client(x, y) {
    const r = this.canvas.getBoundingClientRect();
    return [(x / this.width + 0.5) * r.width, (0.5 - y / this.height) * r.height];
  }
  touchingPoint(id, x, y) {
    const [cx, cy] = this.client(x, y);
    return this.renderer.pick(cx, cy, 1, 1, [id]) === id;
  }
  touchingColor(id, colour, mine) {
    return mine ? this.renderer.isTouchingColor(id, colour, mine) : this.renderer.isTouchingColor(id, colour);
  }
  pick(x, y) {
    const [cx, cy] = this.client(x, y);
    const id = this.renderer.pick(cx, cy, 1, 1, [...this.actorOf.keys()]);
    return id >= 0 && this.actorOf.has(id) ? id : null;
  }
  // ------------------------------------------------------------ speech bubbles
  bubble(id, kind, text2) {
    const had = this.bubbles.get(id);
    if (!kind || !text2) {
      if (had) {
        this.renderer.destroyDrawable(had.drawable, "sprite");
        this.renderer.destroySkin(had.skin);
        this.bubbles.delete(id);
      }
      return;
    }
    const b = this.bounds(id);
    if (!b) return;
    let bub = had;
    if (!bub) {
      const skin = this.renderer.createTextSkin(kind, text2, true);
      const drawable = this.renderer.createDrawable("sprite");
      this.renderer.updateDrawableSkinId(drawable, skin);
      bub = { drawable, skin, left: true };
      this.bubbles.set(id, bub);
    }
    const [w, h] = this.renderer.getCurrentSkinSize(bub.skin);
    const W = this.width / 2, H = this.height / 2;
    const left = b.right + w <= W;
    bub.left = left;
    this.renderer.updateTextSkin(bub.skin, kind, text2, left);
    const x = left ? b.right : b.left - w;
    const y = Math.min(b.top + h, H);
    this.renderer.updateDrawablePosition(bub.drawable, [Math.max(-W, Math.min(W - w, x)), y]);
    this.renderer.setDrawableOrder(bub.drawable, Infinity, "sprite");
  }
  backdrop(index) {
    const skins = this.skins.get("") ?? [];
    const skin = skins[index];
    if (skin !== void 0) this.renderer.updateDrawableSkinId(this.backdropId, skin);
  }
  // ------------------------------------------------------------ pen
  penLine(pen, x0, y0, x1, y1) {
    this.renderer.penLine(this.penSkin, { color4f: penRgba(pen), diameter: pen.size }, x0, y0, x1, y1);
  }
  stamp(id) {
    this.renderer.penStamp(this.penSkin, id);
  }
  penClear() {
    this.renderer.penClear(this.penSkin);
  }
  // ------------------------------------------------------------ sound
  /** Every sound goes through one volume (the project's). */
  out() {
    const c = this.audio;
    if (!this.master) {
      this.master = c.createGain();
      this.master.connect(c.destination);
    }
    return this.master;
  }
  masterVolume(v4) {
    if (this.audio) this.out().gain.value = Math.max(0, Math.min(100, v4)) / 100;
  }
  soundLength(actor2, index) {
    return this.buffers.get(actor2)?.[index]?.duration ?? 0;
  }
  playSound(actor2, index, fx, opts = {}) {
    const buf = this.buffers.get(actor2)?.[index];
    if (!buf || !this.audio) return null;
    const c = this.audio;
    void c.resume();
    const gain = c.createGain();
    const pan = c.createStereoPanner();
    gain.connect(pan).connect(this.out());
    let fxNow = fx;
    const rate = () => 2 ** (fxNow.pitch / 120) * (opts.speed ?? 1);
    let src = null;
    let from = Math.max(0, opts.offset ?? 0), startedAt = 0, paused = false, over = false;
    let end;
    const done = new Promise((r) => {
      end = r;
    });
    const apply = (f) => {
      fxNow = f;
      gain.gain.value = Math.max(0, Math.min(100, f.volume)) / 100;
      pan.pan.value = Math.max(-100, Math.min(100, f.pan)) / 100;
      if (src) src.playbackRate.value = rate();
    };
    const begin = () => {
      const s = c.createBufferSource();
      s.buffer = buf;
      s.loop = !!opts.loop;
      s.playbackRate.value = rate();
      s.connect(gain);
      s.onended = () => {
        if (s === src && !paused) {
          over = true;
          end();
        }
      };
      startedAt = c.currentTime;
      s.start(0, opts.loop ? from % buf.duration : Math.min(from, buf.duration));
      src = s;
    };
    apply(fx);
    if (from >= buf.duration && !opts.loop) {
      end();
      return { done, stop() {
      }, setFx: apply, index };
    }
    begin();
    const stopSrc = () => {
      const s = src;
      src = null;
      try {
        s?.stop();
      } catch {
      }
    };
    return {
      done,
      index,
      setFx: apply,
      get paused() {
        return paused;
      },
      stop: () => {
        paused = false;
        stopSrc();
        if (!over) {
          over = true;
          end();
        }
      },
      pause: () => {
        if (paused || over || !src) return;
        from += (c.currentTime - startedAt) * rate();
        paused = true;
        stopSrc();
      },
      resume: () => {
        if (!paused || over) return;
        paused = false;
        begin();
      }
    };
  }
  // ------------------------------------------------------------ extras
  colourAt(x, y) {
    const [cx, cy] = this.client(x, y);
    const c = this.renderer.extractColor(cx, cy, 1)?.color;
    const hex = (n) => Math.round(n).toString(16).padStart(2, "0");
    return c ? `#${hex(c.r)}${hex(c.g)}${hex(c.b)}` : "#ffffff";
  }
  /** The first place in the draw list that's an actor's (after the backdrop and the pen). */
  spriteBase() {
    return this.renderer.getDrawableOrder(this.penDrawable) + 1;
  }
  layerOf(id) {
    return this.renderer.getDrawableOrder(id) - this.spriteBase() + 1;
  }
  setLayer(id, layer) {
    const now = this.layerOf(id);
    if (now > 0) this.renderer.setDrawableOrder(id, layer - now, "sprite", true);
  }
  placeBy(id, other, where) {
    const mine = this.layerOf(id), theirs = this.layerOf(other);
    const want = where === "front" ? mine < theirs ? theirs : theirs + 1 : mine < theirs ? theirs - 1 : theirs;
    this.setLayer(id, Math.max(1, want));
  }
  /** A picture drawn on a little canvas, stamped onto the pen layer at its place, then let go. */
  stampCanvas(draw, left, top, w, h) {
    const k = 2;
    const cv = document.createElement("canvas");
    cv.width = Math.max(1, Math.ceil(w * k));
    cv.height = Math.max(1, Math.ceil(h * k));
    const g = cv.getContext("2d");
    g.scale(k, k);
    draw(g);
    const skin = this.renderer.createBitmapSkin(cv, k, [0, 0]);
    const d = this.renderer.createDrawable("sprite");
    this.renderer.updateDrawableSkinId(d, skin);
    this.renderer.updateDrawablePosition(d, [left, top]);
    this.renderer.penStamp(this.penSkin, d);
    this.renderer.destroyDrawable(d, "sprite");
    this.renderer.destroySkin(skin);
  }
  css = (c) => `rgba(${Math.round(c[0] * 255)}, ${Math.round(c[1] * 255)}, ${Math.round(c[2] * 255)}, ${c[3]})`;
  fill(shape, rgba) {
    if (shape.kind === "circle") {
      if (shape.r <= 0) return;
      const d = shape.r * 2;
      this.stampCanvas((g) => {
        g.fillStyle = this.css(rgba);
        g.beginPath();
        g.arc(shape.r, shape.r, shape.r, 0, Math.PI * 2);
        g.fill();
      }, shape.x - shape.r, shape.y + shape.r, d, d);
      return;
    }
    const xs = shape.points.filter((_, i) => i % 2 === 0), ys = shape.points.filter((_, i) => i % 2 === 1);
    if (xs.length < 3) return;
    const left = Math.min(...xs), top = Math.max(...ys), w = Math.max(...xs) - left, h = top - Math.min(...ys);
    if (w <= 0 || h <= 0) return;
    this.stampCanvas((g) => {
      g.fillStyle = this.css(rgba);
      g.beginPath();
      xs.forEach((x, i) => i ? g.lineTo(x - left, top - ys[i]) : g.moveTo(x - left, top - ys[i]));
      g.closePath();
      g.fill();
    }, left, top, w, h);
  }
  font = (size) => `${size}px Helvetica, Arial, sans-serif`;
  textWidth(text2, size) {
    const g = document.createElement("canvas").getContext("2d");
    g.font = this.font(size);
    return g.measureText(text2).width;
  }
  print(text2, x, y, size, rgba) {
    if (!text2) return;
    const w = this.textWidth(text2, size) + 2, h = size * 1.3;
    this.stampCanvas((g) => {
      g.font = this.font(size);
      g.fillStyle = this.css(rgba);
      g.textBaseline = "alphabetic";
      g.fillText(text2, 1, size);
    }, x - 1, y + size, w, h);
  }
  stageEffect(effect, value = 0) {
    if (effect === null) this.filters.clear();
    else this.filters.set(effect, value);
    const css = [...this.filters].map(([e, v4]) => {
      switch (e) {
        case "blur":
          return `blur(${Math.max(0, v4) / 10}px)`;
        case "hue":
          return `hue-rotate(${v4}deg)`;
        case "sepia":
          return `sepia(${Math.max(0, Math.min(100, v4))}%)`;
        case "invert":
          return `invert(${Math.max(0, Math.min(100, v4))}%)`;
        case "grayscale":
          return `grayscale(${Math.max(0, Math.min(100, v4))}%)`;
        case "saturation":
          return `saturate(${Math.max(0, 100 + v4)}%)`;
      }
      return "";
    }).join(" ");
    this.canvas.style.filter = css;
  }
  fps() {
    return this.frames.length;
  }
  mouse() {
    return { ...this.pointer };
  }
};

// src/langs/js/export-entry.ts
var $ = (id) => document.getElementById(id);
var data = await (await fetch("./scene.json")).json();
document.title = data.name;
$("name").textContent = data.name;
var out = $("out");
var line = (kind, text2) => {
  $("empty")?.remove();
  const el = document.createElement("div");
  el.className = `line ${kind}`;
  el.textContent = text2;
  out.append(el);
  out.scrollTop = out.scrollHeight;
};
var real = { log: console.log, warn: console.warn, error: console.error };
for (const kind of ["log", "warn", "error"]) console[kind] = (...parts2) => {
  real[kind](...parts2);
  line(kind, parts2.map((p) => show(p)).join(" "));
};
console.info = console.log;
console.clear = () => {
  out.textContent = "";
};
var ask = (q) => new Promise((resolve) => {
  const form = $("ask");
  $("question").textContent = q;
  form.hidden = false;
  if (q) line("asked", q);
  const input = $("answer");
  input.value = "";
  input.focus();
  form.onsubmit = (e) => {
    e.preventDefault();
    form.hidden = true;
    line("answer", `> ${input.value}`);
    resolve(input.value);
  };
});
var stage;
if (data.scene) {
  document.body.classList.add("has-stage");
  const canvas = document.createElement("canvas");
  canvas.id = "stage";
  $("stagebox").append(canvas);
  stage = new RunnerStage(canvas, data.scene);
  await stage.load(data.assets ?? { costumes: {}, sounds: {}, files: {} });
  new ResizeObserver(() => stage.fit()).observe($("stagebox"));
}
var setStatus = (s) => {
  document.body.dataset.status = s;
  $("state").textContent = { running: "Running", done: "Finished", stopped: "Stopped", failed: "Stopped: error" }[s] ?? s;
  $("stop").disabled = s !== "running";
};
var nova = new Nova({
  print: (kind, parts2) => line(kind, parts2.map((p) => show(p)).join(" ")),
  clear: () => {
    out.textContent = "";
  },
  ask,
  status: (s) => {
    if (document.body.dataset.status !== "failed") setStatus(s);
  },
  failed: (e) => {
    line("error", e instanceof Error ? `${e.name !== "Error" ? `${e.name}: ` : ""}${e.message}` : show(e));
    real.error(e);
    setStatus("failed");
  },
  restart: () => location.reload(),
  storageKey: `novacode:${data.storageKey}`,
  stage,
  scene: data.scene
});
if (stage) {
  const canvas = $("stage");
  canvas.addEventListener("pointerdown", () => {
    const m = stage.mouse();
    const d = nova.draggableAt(m.x, m.y);
    if (d) nova.startDrag(d, m.x, m.y);
    else nova.click(m.x, m.y);
  });
  addEventListener("pointerup", () => nova.endDrag());
}
$("stop").onclick = () => nova.stopAll(false);
$("again").onclick = () => location.reload();
$("again").disabled = false;
addEventListener("keydown", (e) => {
  if (e.key === "Escape") nova.stopAll(false);
});
var api = nova.api();
var {
  setShared,
  actor,
  onStart,
  onStop,
  onKey,
  onMessage,
  onAnyMessage,
  every,
  wait: wait2,
  waitUntil,
  frame,
  breathe,
  passStop,
  stopAll,
  restart,
  program,
  broadcast,
  broadcastAndWait,
  answer,
  timer,
  resetTimer,
  deltaTime,
  save,
  load,
  isSaved,
  savedNames,
  forget,
  forgetAll,
  words: words2,
  radians,
  degrees,
  roundTo,
  wrap,
  lerp,
  mapRange,
  isPrime,
  factorial,
  gcd,
  lcm,
  random: random2,
  countOf,
  capitalize,
  sliceStep,
  indexesOf,
  changeKey,
  withoutKey,
  renameKey,
  swapKeysAndValues,
  isDict,
  withoutItem,
  shared,
  today,
  timeNow,
  isDate,
  timestampOf,
  daysBetween,
  timeUntil,
  datePlus,
  dateOf,
  formatDate,
  daysInMonth,
  hms,
  stage: stageActor,
  onStageClick,
  onBackdrop,
  switchBackdrop,
  switchBackdropAndWait,
  nextBackdrop,
  backdropNumber,
  backdropName,
  keyPressed,
  mouseX,
  mouseY,
  mouseDown,
  stopAllSounds,
  penClear,
  cloneOf,
  propertyOf,
  onKeyUp,
  watch,
  messageName,
  timerValue,
  timerStart,
  timerPause,
  timerResume,
  timerSet,
  timerReset,
  timerDelete,
  isPaused,
  pauseId,
  resumeId,
  stopId,
  threadStart,
  debugCount,
  debugTimerStart,
  debugTimerEnd,
  debugRunning,
  becameTrue,
  daysSince2000,
  noise: noise4,
  noise2: noise22,
  noise3: noise32,
  fractalNoise: fractalNoise2,
  ease: ease2,
  tween: tween2,
  seededRandom: seededRandom2,
  textBetween: textBetween2,
  textCase: textCase2,
  encodeText: encodeText2,
  decodeText: decodeText2,
  textDelete: textDelete2,
  textInsert: textInsert2,
  formatNumber: formatNumber2,
  textToNumbers: textToNumbers2,
  numbersToText: numbersToText2,
  rgb: rgb2,
  colourChannel: colourChannel2,
  blend: blend2,
  circlesTouch: circlesTouch2,
  inBox: inBox2,
  clock: clock2,
  toward: toward2,
  directionTo: directionTo2,
  turnBetween: turnBetween2,
  rotl: rotl3,
  rotr: rotr3,
  reflect: reflect2,
  hashText: hashText2,
  quickHash,
  shiftLetters,
  vigenere: vigenere2,
  xorHex,
  unxorHex,
  encrypt: encrypt2,
  decrypt: decrypt2,
  uuid: uuid2,
  token: token2,
  secureRandom: secureRandom2,
  instancesFor,
  cloneAt,
  cloneWithData,
  cloneCount,
  cloneExists,
  cloneNumbers,
  lastClone,
  cloneProp,
  cloneSet,
  cloneChange,
  deleteCloneNum,
  deleteClones,
  nearestClone,
  tell,
  tellAndWait,
  stopActor,
  setOf,
  actorTouching,
  actorVisible,
  showActor,
  hideActor,
  layerOfActor,
  colourAt,
  keyHit,
  keysHeld,
  lastKey,
  lastKeyReleased,
  mouseClicked,
  fps,
  pauseTimer,
  resumeTimer,
  setTimer,
  projectVolume,
  setProjectVolume,
  pauseAllSounds,
  resumeAllSounds,
  stageEffect,
  clearStageEffects
} = api;
var askApi = api.ask;
function $loading(path) {
  nova.module = path;
}
function $start() {
  nova.module = "";
  setStatus("running");
  nova.start(data.main);
}
export {
  $loading,
  $start,
  actor,
  actorTouching,
  actorVisible,
  answer,
  askApi as ask,
  backdropName,
  backdropNumber,
  becameTrue,
  blend2 as blend,
  breathe,
  broadcast,
  broadcastAndWait,
  capitalize,
  changeKey,
  circlesTouch2 as circlesTouch,
  clearStageEffects,
  clock2 as clock,
  cloneAt,
  cloneChange,
  cloneCount,
  cloneExists,
  cloneNumbers,
  cloneOf,
  cloneProp,
  cloneSet,
  cloneWithData,
  colourAt,
  colourChannel2 as colourChannel,
  countOf,
  dateOf,
  datePlus,
  daysBetween,
  daysInMonth,
  daysSince2000,
  debugCount,
  debugRunning,
  debugTimerEnd,
  debugTimerStart,
  decodeText2 as decodeText,
  decrypt2 as decrypt,
  degrees,
  deleteCloneNum,
  deleteClones,
  deltaTime,
  directionTo2 as directionTo,
  ease2 as ease,
  encodeText2 as encodeText,
  encrypt2 as encrypt,
  every,
  factorial,
  forget,
  forgetAll,
  formatDate,
  formatNumber2 as formatNumber,
  fps,
  fractalNoise2 as fractalNoise,
  frame,
  gcd,
  hashText2 as hashText,
  hideActor,
  hms,
  inBox2 as inBox,
  indexesOf,
  instancesFor,
  isDate,
  isDict,
  isPaused,
  isPrime,
  isSaved,
  keyHit,
  keyPressed,
  keysHeld,
  lastClone,
  lastKey,
  lastKeyReleased,
  layerOfActor,
  lcm,
  lerp,
  load,
  mapRange,
  messageName,
  mouseClicked,
  mouseDown,
  mouseX,
  mouseY,
  nearestClone,
  nextBackdrop,
  noise4 as noise,
  noise22 as noise2,
  noise32 as noise3,
  numbersToText2 as numbersToText,
  onAnyMessage,
  onBackdrop,
  onKey,
  onKeyUp,
  onMessage,
  onStageClick,
  onStart,
  onStop,
  passStop,
  pauseAllSounds,
  pauseId,
  pauseTimer,
  penClear,
  program,
  projectVolume,
  propertyOf,
  quickHash,
  radians,
  random2 as random,
  reflect2 as reflect,
  renameKey,
  resetTimer,
  restart,
  resumeAllSounds,
  resumeId,
  resumeTimer,
  rgb2 as rgb,
  rotl3 as rotl,
  rotr3 as rotr,
  roundTo,
  save,
  savedNames,
  secureRandom2 as secureRandom,
  seededRandom2 as seededRandom,
  setOf,
  setProjectVolume,
  setShared,
  setTimer,
  shared,
  shiftLetters,
  showActor,
  sliceStep,
  stageActor as stage,
  stageActor,
  stageEffect,
  stopActor,
  stopAll,
  stopAllSounds,
  stopId,
  swapKeysAndValues,
  switchBackdrop,
  switchBackdropAndWait,
  tell,
  tellAndWait,
  textBetween2 as textBetween,
  textCase2 as textCase,
  textDelete2 as textDelete,
  textInsert2 as textInsert,
  textToNumbers2 as textToNumbers,
  threadStart,
  timeNow,
  timeUntil,
  timer,
  timerDelete,
  timerPause,
  timerReset,
  timerResume,
  timerSet,
  timerStart,
  timerValue,
  timestampOf,
  today,
  token2 as token,
  toward2 as toward,
  turnBetween2 as turnBetween,
  tween2 as tween,
  unxorHex,
  uuid2 as uuid,
  vigenere2 as vigenere,
  wait2 as wait,
  waitUntil,
  watch,
  withoutItem,
  withoutKey,
  words2 as words,
  wrap,
  xorHex
};
