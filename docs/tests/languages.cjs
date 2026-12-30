// SPDX-License-Identifier: 0BSD
const {before, test} = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
require('../atlas-core.js');
require('../unicode-data.js');
require('../notation-data.js');
require('../notation-core.js');
require('../languages.js');
const data = require('../language-data.json');
const {languages, scripts, locales} = data;
const sets = data.sets.map(s => s ? s.split(' ') : []);
const U = globalThis.UnicodeData;
before(async () => {
  const orig = globalThis.fetch;
  try {
    globalThis.fetch = async url => {
      assert.equal(url,'./data/unicode.json');
      return {ok:true, json:async () => require('../data/unicode.json')};
    };
    await U.load();
  } finally {
    globalThis.fetch = orig;
  }
});

test('IANA scopes and CLDR locales stay distinct from likely-script defaults', () => {
  assert.equal(data.iana,'2026-12-29');
  assert.equal(data.cldr,'49.1.0');
  assert.match(readFileSync(require.resolve('../languages-LICENSE.txt'),'utf8'),/UNICODE LICENSE V3/);
  assert.equal(typeof initLanguages,'function');
  const tags = new Set(languages.map(([tag]) => tag));
  const known = new Set(locales.map(([tag]) => tag.split('-')[0]));
  assert.equal(tags.size,7924);
  assert.equal(tags.size,languages.length);
  assert.equal(languages.filter(x => x[3]).length,63);
  assert.equal(known.size,253);
  assert.equal(new Set(locales.map(([tag]) => tag)).size,656);
  assert.equal(locales.length,656);
  assert.equal(languages.filter(([tag,,sc]) => sc && !known.has(tag)).length,7024);
  for (const [tag,name,sc] of languages) {
    assert.match(tag,/^[a-z]{2,3}$/);
    assert.ok(name.length);
    if (sc && !scripts[sc]) assert.ok(['Hans','Hant','Jpan','Kore','Latg','Latf'].includes(sc));
  }
  for (const [tag,,...ids] of locales) {
    assert.ok(tags.has(tag.split('-')[0]));
    assert.equal(ids.length,8);
    assert.ok(ids.every(i => Number.isInteger(i) && sets[i]));
    assert.ok(ids.some(i => sets[i].length));
  }
  assert.ok(tags.has('nv') && !known.has('nv'));
});

test('all 177 script inventories have named characters and fully partition the Atlas', () => {
  assert.equal(data.unicode,U.version);
  const counts = new Map(Object.values(scripts).map(s => [s,0]));
  assert.equal(counts.size,177);
  let total = 0;
  for (const cp of U.named()) {
    const script = U.info(cp).script;
    assert.ok(counts.has(script));
    counts.set(script,counts.get(script)+1);
    total++;
  }
  assert.equal(total,172808);
  assert.ok([...counts.values()].every(n => n>0));
  assert.equal(counts.get(scripts.Jurc),965);
});

test('each pooled exemplar survives the Notation text codec without normalization', () => {
  assert.equal(new Set(data.sets).size,795);
  assert.equal(sets.length,795);
  const distinct = new Set(sets.flat());
  assert.equal(distinct.size,22437);
  assert.equal([...distinct].filter(s=>Array.from(s).length>1).length,576);
  let total=0, sequences=0;
  for (const xs of sets) {
    assert.equal(new Set(xs).size,xs.length);
    for (const s of xs) {
      total++;
      if (Array.from(s).length>1) sequences++;
      assert.ok(s && U.segment(s).length);
      for (const c of s) assert.equal(U.info(c.codePointAt(0)).status,'assigned');
      const ids=Notation.scan(s,'text').certificate.ids;
      assert.deepEqual(ids,Array.from(s,c=>c.codePointAt(0)));
      assert.equal(Notation.decode(ids),s);
    }
  }
  assert.equal(total,50218);
  assert.equal(sequences,934);
});

test('exact sequence membership, invisibles, supplementary planes and mixed scripts', () => {
  const members = (tag,group=0) => sets[locales.find(([code]) => tag===code)[2+group]];
  assert.ok(members('es-MX').includes('ñ'));
  assert.ok(!members('es-MX').includes('n\u0303'));
  assert.equal(U.segment('n\u0303').length,1);
  assert.ok(members('hu').includes('dzs'));
  assert.equal(U.segment('dzs').length,3);
  assert.ok(members('ar',1).includes('\u200d'));
  assert.ok(members('ar',3).includes('\u061c'));
  assert.ok(members('suz-Sunu').includes('\u{11bc0}'));
  const sample='x̂₂ ≠ س\u200dم १२३ かな 漢字';
  assert.equal(Notation.decode(Notation.scan(sample,'text').certificate.ids),sample);
});
