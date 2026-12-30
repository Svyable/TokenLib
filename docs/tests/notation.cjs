// SPDX-License-Identifier: 0BSD
const test = require('node:test');
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const {createHash} = require('node:crypto');
require('../atlas-core.js');
require('../notation-data.js');
require('../notation-core.js');
const {scan, raise, lower, decode} = Notation;
const g = require('../geek-notation.json');
const latex = s => scan(s,'latex').tokens;
const lean = name => readFileSync(require.resolve('../../TokenLib/Semantics/'+name+'.lean'),'utf8');

test('exact v1 IDs for the observed control words, with lossless scalar fallback',()=>{
  const samples = [
    ...g.entries.flatMap(e=>[e.latex,...e.aliases,...e.examples]),
    ...g.equations.flatMap(e=>[e.latex,...e.parts.map(p=>p.latex)]),
    ...g.notation.map(e=>e.latex)
  ];
  const names = [...new Set(samples.flatMap(s=>latex(s).filter(t=>t.kind==='controlWord')
    .map(t=>t.text.slice(1))))].sort();
  assert.equal(names.length,307);
  assert.equal(createHash('sha256').update(names.join(' ')).digest('hex'),
    '266f68716ea867b3e7f4c29a6dde251c3b54d7529ae70d764709509fc35e89bb');
  assert.equal(lean('NotationIds').match(/^def names := "([^"]+)"/m)[1],names.join(' '));
  for (const [i,name] of names.entries()) {
    const word='\\'+name;
    assert.deepEqual(latex(word)[0].ids,[0x110000+i]);
    assert.equal(decode([0x110000+i]),word);
    assert.equal(scan(word,'text').certificate.ids.length,word.length);
  }
  assert.equal(latex('\\alphax')[0].ids.length,7);
  assert.equal(latex('%\\alpha')[0].ids.length,7);
  for (const id of [0xd800,0xdfff,0x110000+307,-1,0.5,'2']) assert.throws(()=>decode([id]));
});

test('one-atom arguments, nested groups, escapes and comments',()=>{
  const roles = s=>latex(s).map(t=>t.script||'-').join(' ');
  assert.equal(roles('x^12'),'- - sup -');
  assert.equal(roles('x^{12}'),'- - sup sup sup sup');
  assert.equal(roles('x^{a_{2}b}c'),'- - sup sup sup sub sub sub sup sup -');
  assert.equal(roles('x^ \\alpha_ %}\r\ni'),'- - - sup - - - - - sub');
  assert.deepEqual(latex('\\_\\{%}\r\n\\').map(t=>t.kind),
    ['controlSymbol','controlSymbol','comment','space','space','danglingEscape']);
  assert.equal(scan('x_{}','text').tokens.every(t=>t.kind==='scalar'),true);
  assert.equal(scan('x^}%{\n{\\','latex').issues.length,4);
  assert.equal(scan('x^}%{\n{\\','text').issues.length,0);
  assert.throws(()=>scan('\ud800','text'),/surrogate/);
  assert.throws(()=>scan('a'.repeat(4097),'text'),/4096/);
  assert.throws(()=>scan('x','TeX'));
});

test('every reversible pair matches Lean and all compatibility tags remain inspectable',()=>{
  const source = lean('ScriptCodec');
  for (const [level,count] of [['sub',68],['sup',300]]) {
    const read = field => source.match(new RegExp('def '+level+field+' := scalars! "([^"]+)"'))[1];
    const base=read('Base'), glyph=read('Glyph');
    assert.equal(Array.from(base).length,count);
    assert.equal(raise(base,level),glyph);
    assert.equal(lower(glyph,level),base);
    assert.equal(Array.from(Notation.tables[level].glyph).length,count);
  }
  for (const [c,[level,base]] of Object.entries(NotationData.scripts)) {
    const [t] = latex(c);
    assert.equal(t.kind,level+'Glyph');
    assert.equal(t.base,base);
    if (Array.from('ªºᵌ™℠🅪🅫🅬').includes(c)) assert.throws(()=>lower(c,level));
    else assert.equal(raise(lower(c,level),level),c);
  }
  assert.equal(Object.keys(NotationData.scripts).length,376);
  assert.equal(raise('i−1','sub'),'ᵢ₋₁');
  assert.throws(()=>raise('i-1','sub'),/U\+2212/);
  assert.throws(()=>lower('₁²','sub'));
});

test('each spelling covers exactly the same UTF-8 bytes and distinct scalar sequence',()=>{
  const strings=['é','e\u0301','x²','x^2','x^{2}','x₂','x2','x_2','x_{2}','👩‍🔬','\u0000\ufeff','𝑥',''];
  const seen = new Set();
  for (const s of strings) {
    const {tokens,certificate} = scan(s,'latex');
    const bytes = Atlas.utf8.encode(s);
    let start=0, from=0;
    for (const t of tokens) {
      assert.equal(t.start,start);
      assert.equal(t.from,from);
      assert.ok(t.end>start && t.to>from);
      assert.deepEqual(Atlas.utf8.encode(t.text),bytes.slice(start,t.end));
      assert.equal(Array.from(s).slice(from,t.to).join(''),t.text);
      start=t.end; from=t.to;
    }
    assert.equal(start,bytes.length);
    assert.equal(from,Array.from(s).length);
    assert.equal(decode(certificate.ids),s);
    seen.add(JSON.stringify(certificate.ids));
  }
  assert.equal(seen.size,strings.length);
});
