// SPDX-License-Identifier: 0BSD
const test = require('node:test');
const assert = require('node:assert/strict');
require('../portable-core.js');
const {spell, read, pack, unpack, slotChar, slotOf} = globalThis.Portable;
const slash = '\\';

test('ASCII identity, backslashes, controls and canonical hexadecimal', () => {
  const printable = String.fromCharCode(...Array.from({length: 95}, (_, i) => i + 32));
  assert.equal(spell(printable), printable.replace('\\', '\\\\'));
  assert.equal(spell('\x00\t\n\r\x1f \x7e\x7fπ😀'), '\\u{0}\\u{9}\\u{A}\\u{D}\\u{1F} ~\\u{7F}\\u{3C0}\\u{1F600}');
  assert.equal(spell('\\u{3C0}'), '\\\\u{3C0}');
  assert.equal(read('\\\\u{3C0}'), '\\u{3C0}');
  assert.equal(read('\\u{3C0}'), 'π');
  assert.equal(read(''), '');
  assert.equal(pack([]), '');
  assert.deepEqual(unpack(''), []);
});

test('exact source across scripts, spelling variants and emoji sequences', () => {
  const examples = [
    'xᵢ²', 'x_i^2', '\\alpha_{i}^{2}', 'n\u0303', 'ñ', 'café', 'cafe\u0301',
    'dzs', 'Tiếng Việt', 'Ελληνικά', 'Київ', 'ᐃᓄᒃᑎᑐᑦ', 'አማርኛ', '𐐀', '𓂀',
    'العَرَبِيَّة', 'فارسی\u200C', 'שָׁלוֹם', '\u2067ABC\u2069', 'हिन्दी', 'বাংলা',
    'မြန်မာ', 'ไทย', '한국어', '한', '한', '漢字かな', 'A👩🏽‍🔬!', '🏳️‍🌈', '🇲🇽',
    '✈', '✈️', '1️⃣', '👨‍👩‍👧‍👦', '\ufeffA\r\n\u0000', 'π\\u{3C0}'
  ];
  for (const s of examples) {
    const code = spell(s);
    assert.match(code, /^[ -~]*$/);
    assert.equal(read(code), s);
    assert.deepEqual(unpack(pack([s])), [s]);
    assert.equal(pack(unpack(pack([s]))), pack([s]));
  }
  assert.equal(new Set(examples.map(spell)).size, examples.length);
});

test('pinned language names and all CLDR exemplars survive on both sides of a slot', () => {
  const {languages, sets} = require('../language-data.json');
  const exemplars = new Set(sets.flatMap(set => set ? set.split(' ') : []));
  assert.equal(exemplars.size, 22437);
  assert.equal([...exemplars].filter(s => [...s].length > 1).length, 576);
  for (const s of [...languages.map(row => row[1]), ...exemplars]) {
    assert.equal(read(spell(s)), s);
    assert.deepEqual(unpack(pack([s, 82, s])), [s, 82, s]);
  }
});

test('all 1,112,064 scalar values round-trip both as text and literal wire data', () => {
  let total = 0;
  for (let base = 0; base <= 0x10ffff; base += 4096) {
    const points = [];
    for (let n = base; n < base + 4096; n++) {
      if (n < 0xd800 || n > 0xdfff) points.push(n);
    }
    total += points.length;
    const text = String.fromCodePoint(...points);
    const code = spell(text);
    assert.match(code, /^[ -~]*$/);
    assert.equal(read(code), text);
    assert.deepEqual(unpack(pack([text])), [text]);
  }
  assert.equal(total, 1112064);
});

test('all 137,468 private slots have ordered, reversible, distinct wire meanings', () => {
  let id = 0;
  for (const [lo, hi] of [[0xe000, 0xf8ff], [0xf0000, 0xffffd], [0x100000, 0x10fffd]]) {
    // Immediately before the BMP private-use range lie the surrogate code units.
    assert.equal(slotOf(String.fromCodePoint(lo === 0xe000 ? 0xd7ff : lo - 1)), null);
    assert.equal(slotOf(String.fromCodePoint(hi + 1)), null);
    const slots = [];
    for (let n = lo; n <= hi; n++, id++) {
      const c = String.fromCodePoint(n);
      assert.equal(slotChar(id), c);
      assert.equal(slotOf(c), id);
      slots.push(id);
    }
    const text = slots.map(slotChar).join('');
    assert.equal(pack(slots), spell(text));
    assert.deepEqual(unpack(spell(text)), slots);
    assert.deepEqual(unpack(pack([text])), [text]);
  }
  assert.equal(id, 137468);
  for (const c of ['A', 'π', '😀', '\u{10FFFF}']) assert.equal(slotOf(c), null);
});

test('literal private glyph, invented symbol, source escape and adjacent text stay distinct', () => {
  const p = slotChar(0);
  assert.equal(pack([0]), '\\u{E000}');
  assert.equal(pack([p]), '\\\\\\u{E000}');
  assert.equal(pack([slash]), slash.repeat(4));
  const examples = [[0], [p], ['\\u{E000}'], [slash, 0], [slash + p], [0, 0], [p, 0], [0, p]];
  assert.equal(new Set(examples.map(pack)).size, examples.length);
  for (const parts of examples) assert.deepEqual(unpack(pack(parts)), parts);
  const input = ['', 'ab', '', p, 0, '', 6400, '👩', '\u200D', '🔬', 137467, slash, ''];
  const ascii = pack(input);
  assert.deepEqual(unpack(ascii), ['ab' + p, 0, 6400, '👩‍🔬', 137467, slash]);
  assert.equal(pack(unpack(ascii)), ascii);
});

test('invalid and noncanonical spellings are rejected at the original ASCII position', () => {
  for (const bad of [
    '\0', '\n', '\t', '\x7f', 'α', '👾', '\ud800', slash, '\\t', '\\x41', '\\U{A}',
    '\\u', '\\u{', '\\u{}', '\\u{A', '\\u{ff}', '\\u{0000}', '\\u{01}', '\\u{0A}',
    '\\u{20}', '\\u{41}', '\\u{5C}', '\\u{7E}', '\\u{D800}', '\\u{DFFF}',
    '\\u{110000}', '\\u{1000000}', '\\u{+A}', '\\u{-1}', '\\u{ 9}', '\\u{xyz}'
  ]) {
    assert.throws(() => read('ab' + bad), /position 3\b/);
    assert.throws(() => unpack('ab' + bad), /position 3\b/);
  }
  assert.throws(() => unpack(spell('😀\\')), /position 10\b/);
  assert.throws(() => unpack(spell('α\\x')), /position 8\b/);
  assert.throws(() => unpack(spell('\\\n')), /position 1\b/);
});

test('reject malformed UTF-16, invalid slots and non-text inputs without coercion', () => {
  for (let n = 0xd800; n <= 0xdfff; n++) {
    const bad = String.fromCharCode(n);
    assert.throws(() => spell('x' + bad), /position 2\b/);
    assert.throws(() => pack([bad]), /surrogate/);
    assert.throws(() => slotOf(bad));
  }
  assert.throws(() => pack(['\ud800', '\udc00']));
  for (const n of [-1, 137468, 0.1, Infinity, NaN, null, true, {}, []]) {
    assert.throws(() => slotChar(n));
    assert.throws(() => pack([n]));
  }
  for (const c of ['', 'ab', '👩‍🔬', null]) assert.throws(() => slotOf(c));
  for (const fn of [spell, read, pack, unpack]) assert.throws(() => fn(null));
});

test('certificate format enforces a mode, numeric atom tags and bounded size', () => {
  const {certificate} = globalThis.Portable;
  assert.deepEqual(certificate('tagged', ['π', 82]), {
    format: 'TokenLib.Portable.1', mode:'tagged', atoms:[[0, 960], [1, 82]],
    ascii:spell('π' + slotChar(82))
  });
  assert.equal(certificate('text', [slotChar(82)]).ascii, certificate('tagged', [82]).ascii);
  assert.throws(() => certificate('auto', ['π']));
  assert.throws(() => certificate('text', [82]));
  assert.throws(() => certificate('text', ['a'.repeat(4097)]));
  assert.equal(certificate('tagged', [slotChar(137467).repeat(4096)]).ascii.length, 49152);
});
