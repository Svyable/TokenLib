// SPDX-License-Identifier: 0BSD
// Pure functions shared with executable controls.
(function(root){
  'use strict';
  const utf8=new TextEncoder();
  const hex=(n,w=4)=>n.toString(16).toUpperCase().padStart(w,'0');
  const u=n=>'U+'+hex(n);
  const points=s=>Array.from(s,c=>u(c.codePointAt(0))).join(' ');
  const scalar=n=>Number.isInteger(n)&&n>=0&&n<=0x10ffff&&(n<0xd800||n>0xdfff);
  function safeText(s,limit=4096) {
    if (s.length>limit) throw Error('Use at most '+limit+' UTF-16 units per inspection.');
    for(const c of s) if(!scalar(c.codePointAt(0))) throw Error('An isolated UTF-16 surrogate cannot be encoded as Unicode text.');
    return s;
  }
  function spans(strings) {
    let pos=0;
    return strings.map((text,i)=>{
      const start=pos;
      pos+=utf8.encode(text).length;
      return {text,start,end:pos,i};
    });
  }
  // Intersection of end offsets in the original streams, with a common budget.
  function cut(clusters,streams,limit) {
    const ends=streams.map(ts=>new Set(ts.slice(0,limit).map(t=>t.end)));
    let best=0;
    for(const c of clusters) if(ends.every(e=>e.has(c.end))) best=c.end;
    return best;
  }
  function privateSlot(i) {
    if(!Number.isInteger(i)||i<0||i>=137468) throw Error('Choose a slot from 0 to 137467.');
    return i<6400?0xe000+i:i<71934?0xf0000+i-6400:0x100000+i-71934;
  }
  // A tagged macro cannot collide with any numeric vocabulary ID.
  // Match only exact runs of IDs, never infer a match from a text substring.
  function overlay(ids,book) {
    if(book.some(rule=>!rule.length)) throw Error('Empty phrases are forbidden.');
    const n=ids.length,cost=Array(n+1).fill(0),pick=Array(n).fill(-1);
    for(let i=n-1;i>=0;i--) {
      cost[i]=1+cost[i+1];
      book.forEach((p,j)=>{
        if(i+p.length<=n && 1+cost[i+p.length]<cost[i] && p.every((x,k)=>ids[i+k]===x)){
          cost[i]=1+cost[i+p.length]; pick[i]=j;
        }
      });
    }
    const stream=[];
    for(let i=0;i<n;){
      const j=pick[i];
      if(j<0) stream.push(ids[i++]);
      else { stream.push({macro:j}); i+=book[j].length; }
    }
    const back=stream.flatMap(t=>typeof t==='number'?[t]:book[t.macro]);
    if(back.length!==n||back.some((x,i)=>ids[i]!==x)) throw Error('Expansion failed');
    return {stream,saved:n-stream.length};
  }
  root.Atlas={safeText,utf8,hex,u,points,scalar,spans,cut,privateSlot,overlay};
})(globalThis);
