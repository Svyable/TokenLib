// SPDX-License-Identifier: 0BSD
// Run after python3 scripts/build_unicode.py. No network needed at test time.
const {before, test} = require('node:test');
const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const {readFileSync} = require('node:fs');
const {join} = require('node:path');
const pins = require('./unicode-sources.json');
require('../docs/unicode-data.js');

const db = globalThis.UnicodeData;
before(async () => {
  const originalFetch = globalThis.fetch;
  let attempts = 0;
  try {
    assert.throws(() => db.info(65), /load/);
    globalThis.fetch = async url => {
      assert.equal(url, './data/unicode.json');
      if (++attempts === 1) return {ok: false, status: 503};
      const raw = JSON.parse(readFileSync(join(__dirname, '../docs', url), 'utf8'));
      for (const key of Object.keys(pins)) assert.deepEqual(raw[key], pins[key]);
      return {ok: true, json: async () => raw};
    };
    await assert.rejects(db.load(), /503/);
    const pending = db.load();
    assert.equal(await db.load(), db);
    assert.equal(await pending, db);
    assert.equal(attempts, 2);
  } finally {
    globalThis.fetch = originalFetch;
  }
});

test('versioned inputs, embedded Unicode license and release totals', () => {
  assert.equal(db.version, '18.0.0');
  assert.match(db.license, /UNICODE LICENSE V3/);
  assert.equal(createHash('sha256').update(db.license).digest('hex'), pins.licenseSha256);
  assert.deepEqual(db.stats, {
    codePoints: 1114112, scalars: 1112064, named: 172808, controls: 65,
    privateUse: 137468, surrogates: 2048, noncharacters: 66, unassigned: 801657,
    blocks: 353, scripts: 177, aliases: 481, emoji: 3972, zwj: 1614
  });
});

test('labels, correction and control aliases, multiword scripts and block gaps', () => {
  assert.deepEqual(db.info(65), {
    cp: 65, name: 'LATIN CAPITAL LETTER A', category: 'Lu', script: 'Latin',
    block: 'Basic Latin', status: 'assigned', aliases: []
  });
  assert.equal(db.info(0x01A2).name, 'LATIN CAPITAL LETTER OI');
  assert.deepEqual(db.info(0x01A2).aliases, ['LATIN CAPITAL LETTER GHA']);
  assert.equal(db.info(10).status, 'control');
  assert.ok(db.info(10).aliases.includes('LF'));
  assert.equal(db.info(0x18CFF).script, 'Khitan_Small_Script');
  assert.equal(db.info(0x40000).block, 'No_Block');
  assert.equal(db.info(0x0378).script, 'Unknown');
  assert.equal(db.blocks.length, db.stats.blocks);
  for (const {start, end, name} of db.blocks) {
    assert.equal(db.info(start).block, name);
    assert.equal(db.info(end).block, name);
  }
});

test('algorithmic names including Unicode 18 additions', () => {
  for (const [cp, name] of [
    [0xAC00, 'HANGUL SYLLABLE GA'], [0xD7A3, 'HANGUL SYLLABLE HIH'],
    [0x4E12, 'CJK UNIFIED IDEOGRAPH-4E12'],
    [0x2F89F, 'CJK COMPATIBILITY IDEOGRAPH-2F89F'],
    [0x18CFF, 'KHITAN SMALL SCRIPT CHARACTER-18CFF'],
    [0x18E00, 'JURCHEN CHARACTER-18E00'], [0x3FC3F, 'SMALL SEAL CHARACTER-3FC3F']
  ]) assert.equal(db.info(cp).name, name);
});

test('the entire code space partitions exactly and every UCD name round-trips', () => {
  const counts = {}, scripts = new Set(), named = db.named();
  const hash = createHash('sha256');
  let aliases = 0;
  for (let cp = 0; cp < 0x110000; cp++) {
    const item = db.info(cp);
    counts[item.status] = (counts[item.status] || 0) + 1;
    scripts.add(item.script);
    aliases += item.aliases.length;
    if (item.status === 'assigned') {
      assert.equal(named.next().value, cp);
      hash.update(cp + ';' + item.name + '\n');
    }
  }
  assert.equal(named.next().done, true);
  // Independently expanded DerivedName.txt in source order as decimal;name LF.
  assert.equal(hash.digest('hex'), 'f5c1df14a5879cfd5dbf7b22d15b0eb811cf844d73253d48f479cc44c15742aa');
  assert.deepEqual(counts, {
    assigned: 172808, control: 65, 'private-use': 137468, surrogate: 2048,
    noncharacter: 66, unassigned: 801657
  });
  scripts.delete('Unknown');
  assert.equal(scripts.size, db.stats.scripts);
  assert.equal(aliases, db.stats.aliases);
});

test('invalid inputs, surrogate boundaries, plane ends and private use', () => {
  for (const cp of [-1, 0x110000, NaN, 1.2, '65', null]) {
    assert.throws(() => db.info(cp), RangeError);
  }
  for (const cp of [0xD800, 0xDFFF]) assert.equal(db.info(cp).status, 'surrogate');
  for (const cp of [0xE000, 0xF8FF, 0xF0000, 0x10FFFD]) {
    assert.equal(db.info(cp).status, 'private-use');
  }
  for (let plane = 0; plane < 17; plane++) {
    for (const last of [0xFFFE, 0xFFFF]) {
      assert.equal(db.info(plane * 65536 + last).status, 'noncharacter');
    }
  }
  assert.equal(db.info(0xFDD0).status, 'noncharacter');
  assert.equal(db.info(0x0378).status, 'unassigned');
});

test('RGI keyboard keeps joins, selectors, flags, components and new emoji', () => {
  const byText = new Map(db.emoji.map(e => [e.text, e]));
  assert.equal(db.emoji.length, db.stats.emoji);
  assert.equal(byText.size, db.stats.emoji);
  assert.equal(db.emoji.filter(e => e.text.includes('\u200d')).length, db.stats.zwj);
  assert.equal(byText.get('👩‍💻').name, 'woman technologist');
  assert.equal(byText.get('🇲🇽').group, 'Flags');
  assert.equal(byText.get('1\uFE0F\u20E3').name, 'keycap: 1');
  assert.equal(byText.has('1\u20E3'), false);
  assert.equal(byText.get('🏽').group, 'Component');
  assert.equal(byText.get(String.fromCodePoint(0x1FAEB)).name, 'cracking face');
  for (const {text, name} of db.emoji) assert.deepEqual(db.segment(text), [text], name);
});

test('all 853 Unicode 18.0 default extended grapheme conformance vectors', () => {
  const {version, vectors} = require('../docs/data/grapheme-tests.json');
  assert.equal(version, db.version);
  assert.equal(vectors.length, 853);
  vectors.forEach((expected, i) => {
    const text = expected.join('');
    const clusters = db.segment(text);
    assert.deepEqual(clusters, expected, 'GraphemeBreakTest case ' + (i + 1));
    assert.equal(clusters.join(''), text);
  });
});

test('segmentation rejects unpaired surrogates and preserves original scalar sequences', () => {
  assert.deepEqual(db.segment(''), []);
  for (const s of ['\uDC00', '\uD800x', '𐀀\uDFFF', 'a\uDBFF']) {
    assert.throws(() => db.segment(s), /surrogate/);
  }
  assert.throws(() => db.segment(0), TypeError);
  assert.deepEqual(db.segment('ée\u0301\r\n🇲🇽🇺🇸🇨'), ['é', 'e\u0301', '\r\n', '🇲🇽', '🇺🇸', '🇨']);
  assert.deepEqual(db.segment('\u1CF5\u0995'), ['\u1CF5\u0995']);
  const long = '👩' + '\u0308'.repeat(10000) + '\u200D💻';
  assert.deepEqual(db.segment(long), [long]);
});
