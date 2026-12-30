// SPDX-License-Identifier: 0BSD
'use strict';
// Load only on opening the map. Counts are measured before deployment.
function costMap({U,$,make,btn,fmt,glyph,u,showText}) {
  const region=$('region'), matrix=$('costMatrix'), size=12;
  let bytes,emoji,initialized=false,loading=false,group='',start=0,matches,matchCount=0;
  let isEmoji=false, labels, population, all;
  const bucket=n=>!isEmoji?n-1:n<=2?n-1:n<=4?2:n<=9?3:4;
  function pair(index){
    if(isEmoji)return emoji[index];
    const v=bytes[index];
    return [v>>4,v&15];
  }
  // Filter by row and column, or use a named union of matrix cells.
  function include(a,b){
    if(group==='reverse')return a>1 && b===1;
    return bucket(a)*labels.length+bucket(b)===group;
  }
  function pairName(g){
    if(g==='any')return 'All lengths';
    if(g==='reverse')return 'Multiple in o200k · one in cl100k';
    const row=Math.floor(g/labels.length),col=g%labels.length;
    return labels[row]+' in o200k · '+labels[col]+' in cl100k';
  }
  function render(){
    const list=$('mapList');
    list.replaceChildren();
    $('pairName').textContent=pairName(group);
    $('mapCount').textContent=matchCount?fmt(start+1)+'–'+fmt(Math.min(start+size,matchCount))+' of '+fmt(matchCount):'No matches';
    $('mapPrev').disabled=start===0;
    $('mapNext').disabled=start+size>=matchCount;
    for(let j=start;j<Math.min(start+size,matchCount);j++){
      const key=matches[j], [a,b]=pair(key);
      const text=isEmoji?U.emoji[key].text:String.fromCodePoint(key);
      const name=isEmoji?U.emoji[key].name:U.info(key).name;
      const row=btn('',()=>showText(text));
      row.append(make('bdi',glyph(text)),make('span',isEmoji?name:u(key)+' · '+name),make('strong',a+' / '+b));
      list.append(row);
    }
  }
  function select(g){
    group=g;
    start=0;
    matchCount=0;
    for(const b of matrix.querySelectorAll('button')){
      const cell=Number(b.dataset.index);
      const selected=cell===group || group==='reverse' && cell>0 && cell%labels.length===0;
      b.setAttribute('aria-pressed',String(selected&&!b.disabled));
    }
    if(g==='any'){
      matches=all;
      matchCount=population;
    }else{
      matches=new Uint32Array(population);
      for(let i=0;i<population;i++){
        const key=all[i], [a,b]=pair(key);
        if(include(a,b))matches[matchCount++]=key;
      }
    }
    render();
  }
  function rebuild(preset='any'){
    const scope=region.value;
    isEmoji=scope==='emoji';
    labels=isEmoji?['1','2','3–4','5–9','10+']:['1','2','3','4'];
    const width=labels.length, grid=Array(width*width).fill(0);
    const block=scope.startsWith('block')?U.blocks[Number(scope.slice(5))]:null;
    const end=isEmoji?emoji.length:(block?block.end+1:bytes.length);
    const begin=block?block.start:0;
    all=new Uint32Array(end-begin);
    let first=0, second=0;
    population=0;
    function add(i){
      const [a,b]=pair(i);
      if(a===0)return;
      all[population++]=i;
      if(a===1)first++;
      if(b===1)second++;
      grid[bucket(a)*width+bucket(b)]++;
    }
    if(scope==='named')for(const cp of U.named())add(cp);
    else if(scope==='private')for(let i=0;i<137468;i++)add(Atlas.privateSlot(i));
    else for(let i=begin;i<end;i++) add(i);
    $('mapStatus').textContent=fmt(population)+(isEmoji?' emoji entries':' scalars')+' · '+region.selectedOptions[0].text;
    matrix.style.setProperty('--bins',width);
    matrix.replaceChildren(make('small','↓ / →'),...labels.map(x=>make('b',x)));
    const peak=Math.log1p(Math.max(...grid));
    grid.forEach((count,index)=>{
      if(index%width===0)matrix.append(make('b',labels[Math.floor(index/width)]));
      const cell=btn(count?fmt(count):'·',()=>select(index));
      cell.disabled=count===0;
      cell.dataset.index=index;
      cell.title=pairName(index)+' · '+fmt(count);
      cell.setAttribute('aria-label',cell.title);
      if(count){
        const strength=Math.log1p(count)/peak;
        const palette=['#e6f3d0','#c3e5b0','#92cda2','#5cac89','#29775e','#153f36'];
        const rank=Math.min(5,Math.floor(6*strength));
        cell.style.background=palette[rank];cell.style.color=rank>=4?'white':'var(--ink)';
      }
      matrix.append(cell);
    });
    $('oneCounts').replaceChildren(...[['o200k only',first-grid[0]],['Both',grid[0]],['cl100k only',second-grid[0]]].map(([title,n])=>{
      const div=make('div');
      div.append(make('small',title),make('strong',fmt(n)));return div;
    }));
    $('mapNote').textContent='Single-token coverage · '+fmt(first)+' in o200k and '+fmt(second)+' in cl100k.';
    select(preset==='both'?0:preset==='high'?width*width-1:preset);
  }
  return async function openMap(){
    if(initialized||loading)return;
    loading=true;
    $('mapStatus').textContent='Opening the measured counts…';
    try{
      const [a,b]=await Promise.all([fetch('./data/costs.bin'),fetch('./data/costs.json')]);
      if(!a.ok||!b.ok)throw Error('Map download failed.');
      const summary=await b.json();
      bytes=new Uint8Array(await a.arrayBuffer());
      emoji=summary.emoji;
      if(bytes.length!==0x110000||summary.version!==U.version||emoji.length!==U.emoji.length)
        throw Error('Data version mismatch.');
      if(globalThis.crypto?.subtle){
        const digest=new Uint8Array(await crypto.subtle.digest('SHA-256',bytes));
        if(Array.from(digest,x=>x.toString(16).padStart(2,'0')).join('')!==summary.sha256)
          throw Error('Map checksum mismatch.');
      }
      const blocks=make('optgroup');
      blocks.label='Unicode blocks';
      for(const [i,block] of U.blocks.entries()){
        if(block.start>=0xd800&&block.end<=0xdfff)continue;
        blocks.append(new Option(block.name,'block'+i));
      }
      region.append(blocks);
      region.onchange=()=>rebuild();
      $('mapPrev').onclick=()=>{start-=size;render();};
      $('mapNext').onclick=()=>{start+=size;render();};
      $('allPairs').onclick=()=>select('any');
      for(const b of $('mapExamples').children)b.onclick=()=>{
        region.value=b.dataset.scope;
        rebuild(b.dataset.preset);
      };
      rebuild('reverse');
      $('costLayout').hidden=false;initialized=true;
    }catch(e){$('mapStatus').textContent=e.message+' Reload to retry.';}
    finally {loading=false;}
  };
}
