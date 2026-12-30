// SPDX-License-Identifier: 0BSD
// Send browser encodings to the independent Lean reader. No generated tables required.
'use strict';
const fs=require('node:fs');
require('../docs/portable-core.js');
const {certificate,slotChar}=globalThis.Portable;
const cases=[];
function exportCase(mode,parts) {
  const cert=certificate(mode,parts);
  const {ascii}=cert;
  cases.push([true,cert],[false,{...cert,ascii:ascii+'!'}]);
  return cert;
}
for(const s of ['',Array.from({length:128},(_,i)=>String.fromCodePoint(i)).join(''),
    'π₂ + 👩🏽‍🔬 · 世界 · क्षि · العربية · עברית · བོད་','é/e\u0301','\\u{3C0}','🧑🏿‍🚀🇲🇽8️⃣2️⃣',
    '\uFEFF\u202E\u2069\u0000\r\n','\uD7FF\uE000\uFFFF\u{10000}\u{10FFFF}']) exportCase('text',[s]);
exportCase('text',['a'.repeat(4096)]);
exportCase('tagged',[slotChar(137467).repeat(4096)]);
const book=require('../docs/language-data.json');
const unique=new Set(book.sets.flatMap(s=>s?s.split(' '):[]));
let line='';
for(const s of unique) {
  if(line.length+s.length>1023){exportCase('text',[line]);line='';}
  line+=s+' ';
}
if(line) exportCase('text',[line]);
for(const id of [0,82,6399,6400,71933,71934,137467]) {
  exportCase('tagged',[id,slotChar(id),'\\',id,'x👨‍👨‍👧']);
}
const g=exportCase('tagged',[82]);
const t=exportCase('text',[slotChar(82)]);
for(const c of [{...g,mode:'text'},{...t,mode:'tagged'},{...t,atoms:[[0,0xd800]]},
   {...g,atoms:[[1,137468]]},{...t,ascii:'\\u{0E052}'},{...t,atoms:[[2,82]]},
   {...g,extra:1},{...g,format:'TokenLib.Portable.2'},{...g,mode:'guess'}]) cases.push([false,c]);
fs.writeFileSync(process.argv[2],JSON.stringify(cases));
console.log('Cross-checking '+unique.size+' unique CLDR exemplars in batches.');
