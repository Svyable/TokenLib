// SPDX-License-Identifier: 0BSD
'use strict';
// Run after npm ci && npm run build. This suite needs no network.
// Refresh each ID column with Python tiktoken==0.12.0 using the pinned ranks:
//   enc = tiktoken.get_encoding(name)
//   row[name] = enc.encode_ordinary(row["text"])
//   assert enc.decode_bytes(row[name]) == row["text"].encode("utf-8")
const {before, after, test} = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const {join} = require('node:path');
const {createHash} = require('node:crypto');
const {Tiktoken} = require('tiktoken/lite');
const reference = require('./atlas-reference.json');
const manifest = require('../data/tokenizers.json');
require('../atlas-core.js');
require('../unicode-data.js');
require('../portable-core.js');
const {safeText, scalar, points, spans, cut, privateSlot, overlay} = globalThis.Atlas;
const db = globalThis.UnicodeData;
const names = ['cl100k_base', 'o200k_base'];
const models = new Map();

before(async () => {
  const originalFetch = globalThis.fetch;
  try {
    globalThis.fetch = async url => {
      assert.equal(url, './data/unicode.json');
      return {ok: true, json: async () => require('../data/unicode.json')};
    };
    await db.load();
  } finally {
    globalThis.fetch = originalFetch;
  }
  for (const name of names) {
    const cfg = require('../data/' + name + '.json');
    models.set(name, new Tiktoken(cfg.bpe_ranks, cfg.special_tokens, cfg.pat_str));
  }
});
after(() => { for (const enc of models.values()) enc.free(); });

test('published WASM, glue and encoder configs match the pinned npm artifacts', () => {
  assert.equal(manifest.version, '1.0.22');
  const npm = join(__dirname, '../../node_modules/tiktoken');
  assert.equal(require(join(npm, 'package.json')).version, manifest.version);
  for (const file of ['tiktoken_bg.wasm', 'tiktoken_bg.js', ...names.map(n => n + '.json')]) {
    const path = file.endsWith('.json') ? 'encoders' : 'lite';
    const bytes = readFileSync(join(__dirname, '../data', file));
    assert.equal(createHash('sha256').update(bytes).digest('hex'), manifest.files[file]);
    assert.ok(bytes.equals(readFileSync(join(npm, path, file))), file);
  }
});

for (const name of names) {
  test(name + ' reproduces Python IDs and original UTF-8 bytes for all 43 cases', () => {
    assert.equal(reference.generator, 'Python tiktoken 0.12.0');
    assert.equal(reference.cases.length, 43);
    assert.equal(reference.rankFileSHA256[name], manifest.encodings[name].rankFileSHA256);
    const enc = models.get(name);
    for (const row of reference.cases) {
      const ids = Array.from(enc.encode_ordinary(safeText(row.text)));
      assert.deepEqual(ids, row[name], row.label);
      assert.ok(ids.every(id => id < manifest.encodings[name].ordinary), row.label);
      const parts = ids.map(id => enc.decode_single_token_bytes(id));
      assert.deepEqual(Buffer.concat(parts), Buffer.from(row.text, 'utf8'), row.label);
    }
  });
}

test('malformed surrogate input fails before UTF-8 replacement or truncation', () => {
  for (const s of ['\ud800', '\udfff', 'a\ud800b', '\udc00\ud800', '🌍\ud800']) {
    assert.throws(() => safeText(s), /surrogate/);
  }
  for (const n of [-1, 3.2, NaN, 0xd800, 0xdfff, 0x110000]) assert.equal(scalar(n), false);
  for (const n of [0, 0xd7ff, 0xe000, 0x10ffff]) assert.equal(scalar(n), true);
  const edge = '🌍'.repeat(2048);
  assert.equal(safeText(edge), edge);
  assert.throws(() => safeText(edge + 'a'), /4096/);
  assert.equal(points('e\u0301👩‍🔬'), 'U+0065 U+0301 U+1F469 U+200D U+1F52C');
});

test('all 137,468 private slots match the Unicode private-use ranges in order', () => {
  const ranges = require('../data/unicode.json').categories.filter(row => row[2] === 'Co');
  let i = 0;
  for (const [a, b] of ranges) {
    for (let cp = a; cp <= b; ++cp) assert.equal(privateSlot(i++), cp);
  }
  assert.equal(i, 137468);
  for (const slot of [-1, 137468, 4.5, '7', NaN, Infinity]) {
    assert.throws(() => privateSlot(slot), /slot/);
  }
});

// Use the IDs from Python, so stream cuts cannot mask a JS encoding error.
function ends(row, name) {
  let end = 0;
  return row[name].map(id => ({end: end += models.get(name).decode_single_token_bytes(id).length}));
}

test('A👩‍🔬! has three graphemes and different cut budgets on the two streams', () => {
  const row = reference.cases.find(r => r.text === 'A👩‍🔬!');
  const gs = spans(db.segment(row.text));
  assert.deepEqual(gs.map(g => [g.text, g.start, g.end]), [['A', 0, 1], ['👩‍🔬', 1, 12], ['!', 12, 13]]);
  const [cl, o] = names.map(name => ends(row, name));
  assert.equal(cut(gs, [cl], 6), 1);
  assert.equal(cut(gs, [o], 6), 12);
  assert.deepEqual(Array.from({length: 11}, (_, b) => cut(gs, [cl, o], b)),
    [0, 1, 1, 1, 1, 1, 1, 1, 1, 12, 13]);
});

test('cut returns the largest whole-grapheme byte prefix common to the original streams', () => {
  for (const row of reference.cases) {
    const gs = spans(db.segment(row.text));
    const streams = names.map(name => ends(row, name));
    for (let b = 0; b <= Math.max(...streams.map(s => s.length)) + 1; b++) {
      // Compare the actual byte prefixes available from zero through b tokens.
      const raw = Buffer.from(row.text);
      const common = streams.map(s => ['', ...s.slice(0, b).map(t => raw.subarray(0, t.end).toString('hex'))]);
      const eligible = gs.filter(g => common.every(list => list.includes(raw.subarray(0, g.end).toString('hex'))));
      assert.equal(cut(gs, streams, b), eligible.at(-1)?.end ?? 0, row.label);
    }
  }
  // The prefix 'a' is cheap to re-encode, but 'ab' has no boundary after 'a'.
  const ab = reference.cases.find(row => row.label === 'extended prefix');
  assert.equal(cut(spans(['a', 'b']), names.map(n => ends(ab, n)), 1), 2);
  assert.equal(cut(spans(['a', 'b', 'c']), [[{end: 2}, {end: 3}], [{end: 1}, {end: 3}]], 1), 0);
});

test('macro tags, repeated matches, aliases, empty phrases and greedy failure', () => {
  assert.throws(() => overlay([], [[]]), /Empty/);
  assert.throws(() => overlay([1], [[1], []]), /Empty/);
  assert.deepEqual(overlay([0, 1, 0], [[0, 1], [0, 1]]), {stream: [{macro: 0}, 0], saved: 1});
  assert.equal(overlay([7, 7, 7, 7, 7], [[7, 7]]).stream.length, 3);
  assert.deepEqual(overlay([10, 11, 12, 13, 14], [[10, 11, 12], [10, 11], [12, 13, 14]]),
    {stream: [{macro: 1}, {macro: 2}], saved: 3});
  const row = reference.cases.find(r => r.label === 'extended prefix');
  const a = reference.cases.find(r => r.label === 'prefix');
  for (const name of names) {
    assert.equal(row[name].length, 1);
    assert.deepEqual(overlay(row[name], [a[name]]).stream, row[name]);
  }
});

// Exhaustively cut the word at subsets of its internal boundaries. Each
// partition needs a subset of the phrase universe and has a known piece count.
// This oracle never uses a suffix recurrence or the solver's tie-breaking.
function partitions(s, universe) {
  if (!s) return [[0, 0]];
  const valid = [];
  for (let cuts = 0; cuts < 1 << (s.length - 1); cuts++) {
    let start = 0, required = 0, pieces = 0;
    for (let i = 1; i <= s.length; i++) {
      if (i < s.length && !(cuts & (1 << (i - 1)))) continue;
      if (i > start + 1) {
        const j = universe.indexOf(s.slice(start, i));
        if (j < 0) { required = -1; break; }
        required |= 1 << j;
      }
      start = i;
      pieces++;
    }
    if (required >= 0) valid.push([required, pieces]);
  }
  return valid;
}

test('65,280 binary stream and dictionary pairs agree with exhaustive segmentation', () => {
  const universe = ['00', '01', '10', '11', '010', '101', '0011', '111'];
  const books = Array.from({length: 1 << universe.length}, (_, mask) =>
    universe.filter((_, i) => mask & (1 << i)).map(s => Array.from(s, Number)));
  let cases = 0;
  for (let i = 1; i < 256; ++i) {
    const s = i.toString(2).slice(1); // all lengths 0 through 7, retaining leading zeroes
    const ids = Array.from(s, Number), options = partitions(s, universe);
    books.forEach((book, mask) => {
      let minimum = ids.length;
      for (const [required, count] of options) {
        if ((mask & required) === required) minimum = Math.min(minimum, count);
      }
      const {stream, saved} = overlay(ids, book);
      assert.equal(stream.length, minimum);
      assert.equal(saved, ids.length - minimum);
      const restored = stream.flatMap(t => typeof t === 'number' ? [t] : book[t.macro]);
      assert.deepEqual(restored, ids);
      cases++;
    });
  }
  assert.equal(cases, 65280);
});

test('portable spelling preserves every emoji entry and its component order', () => {
  const {read, spell, pack, unpack} = globalThis.Portable;
  assert.equal(db.emoji.length, 3972);
  for (const {text} of db.emoji) {
    assert.equal(read(spell(text)), text);
    assert.deepEqual(unpack(pack([82, text, 82])), [82, text, 82]);
  }
});
