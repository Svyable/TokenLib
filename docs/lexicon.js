// SPDX-License-Identifier: 0BSD
'use strict';
globalThis.initLexicon=({$,el,button,select,visible,clip,raw,setSource,download,worker})=>{
  let trace, generation=0, math, design;
  const source=()=>$('source').scrollIntoView({block:'center'});
  const code=(text,cls)=>el('code',visible(text),cls);
  function clearTrace() {
    generation++;
    trace=null;
    $('bpeOutput').hidden=$('saveBpe').disabled=true;
    $('bpeStatus').textContent='Current source · '+(visible(clip(raw(),70))||'empty');
  }
  function offline() {
    clearTrace();
    $('bpeStatus').textContent='Tokenizer unavailable. Reload to retry.';
  }
  function run() {
    clearTrace();
    if (!worker()) return offline();
    if (Atlas.utf8.encode(raw()).length>512) {
      $('bpeStatus').textContent='Use at most 512 UTF-8 bytes for a merge trace.';
      return;
    }
    $('bpeStatus').textContent='Checking both rank tables against the encoder…';
    worker().postMessage({op:'bpe',seq:generation,text:raw()});
  }
  function receive({seq,error,value}) {
    if (seq!==generation) return;
    if (error) { $('bpeStatus').textContent=error; return; }
    trace=value;
    $('bpeOutput').hidden=$('saveBpe').disabled=false;
    $('bpeStatus').textContent='✓ Both ID streams match tiktoken · '+(visible(clip(trace.source,70))||'empty');
    renderBpe();
  }
  function renderBpe() {
    const list=$('bpeSegments'), detail=$('bpeDetail'), chunks=trace.models[$('bpeModel').value];
    const ids=chunks.flatMap(c=>c.ids);
    const count=(n,unit)=>n+' '+unit+(n===1?'':'s');
    $('bpeTotals').textContent=[count(chunks.length,'segment'),
      count(chunks.reduce((n,c)=>n+c.moves.length,0),'merge'),count(ids.length,'token')].join(' · ');
    $('bpeIds').textContent='IDs · '+(ids.join(' ')||'none');
    function show(i) {
      for (const [j,b] of Array.from(list.children).entries()) select(b,i===j);
      const chunk=chunks[i];
      if (!chunk) { detail.textContent='An empty input has no segments.'; return; }
      const {text,ids,moves}=chunk, actions=el('ol');
      const parts=Array.from(Atlas.utf8.encode(text),n=>n.toString(16).padStart(2,'0').toUpperCase());
      detail.replaceChildren(el('div','SEGMENT '+(i+1)+' / '+chunks.length,'kicker'),code(text),
        el('p','UTF-8 · '+parts.join(' ')));
      if (!moves.length && ids.length===1) {
        detail.append(el('p','Direct match · ID '+ids[0]));
        return;
      }
      for (const [j,rank] of moves) {
        const pair=parts.slice(j,j+2);
        const li=el('li');
        li.append('Index '+j+' · ',el('code',pair.join(' + ')),' → rank '+rank);
        actions.append(li);
        parts.splice(j,2,pair.join(' '));
      }
      if (moves.length) detail.append(el('p','Positions start at zero in the current list of pieces.'),actions);
      else detail.append(el('p','No adjacent pair has a rank.'));
      const row=el('div',undefined,'chips');
      ids.forEach((id,j)=>row.append(el('code',parts[j]+' → '+id)));
      detail.append(el('p','Final byte pieces and IDs'),row);
    }
    list.replaceChildren(...chunks.map((c,i)=>button(visible(clip(c.text,26)),()=>show(i))));
    show(0);
  }
  $('bpeModel').onchange=()=>{ if (trace) renderBpe(); };
  $('runBpe').onclick=run;
  $('bpeDemo').onclick=()=>{setSource('aaaaaaaaa','text');run();};
  $('bpeScript').onclick=()=>{setSource('xᵢ²','text');run();};
  $('saveBpe').onclick=()=>download(trace,'BPE');

  function card(row,index) {
    const box=el('div',undefined,'paper'), chips=el('div',undefined,'chips');
    const {heads,rank,capacity}=row, max=BigInt(capacity)-1n;
    const recovered=Lexicon.inflate(heads,rank), bits=max===0n?0:max.toString(2).length;
    for (const label of heads) chips.append(code(label));
    const name=index?'B':'A';
    box.append(el('div',name+'  /  '+heads.length+' LABELS','kicker'),chips,
      el('strong','Rank '+rank+' in 0…'+max),
      el('p',capacity+' spelling choices · '+bits+' fixed-width bits'),
      el('p','Recovered '+name+' · '+(visible(recovered)||'empty')),
      button('Inspect '+name+' ↑',()=>{setSource(recovered,'latex');source();}));
    return box;
  }
  function compare() {
    math=null;
    $('mathCards').replaceChildren();
    try {
      const p=Lexicon.compare($('mathA').value,$('mathB').value);
      $('mathCards').replaceChildren(...p.rows.map(card));
      $('mathStatus').textContent=(p.same?'Same labels':'Different labels')+' · '+
        (p.rows[0].source===p.rows[1].source?'identical source':'different sources')+' · both recovered';
      math=p;
    } catch (e) { $('mathStatus').textContent=e.message; }
    $('saveMath').disabled=!math;
  }
  for (const [title,a,b] of [
    ['Symbols',$('mathA').value,$('mathB').value],['Power','x^2','x^{2}'],['Scope','x^12','x^{12}'],
    ['Command boundary','\\alphax','αx'],['Chemistry','H_{2}O','H₂O'],['82 squares','^{2}'.repeat(82),'²'.repeat(82)]
  ]) $('mathExamples').append(button(title,()=>{ $('mathA').value=a; $('mathB').value=b; compare(); }));
  $('mathExamples').append(button('Use editor as A',()=>{ $('mathA').value=raw(); compare(); }));
  $('mathA').oninput=$('mathB').oninput=compare;
  $('saveMath').onclick=()=>download(math,'Math');
  compare();
  for (const forms of Lexicon.dictionary().values()) $('menuList').append(el('code',forms.join(' · ')));

  function search() {
    design=null;
    const target=$('designResult'), status=$('designStatus');
    target.replaceChildren();
    try {
      const {packet,parses,baseline,poolSize,searches,anchored,first}=
        VocabularyLab.invent($('corpus').value.split('\n'), Number($('slots').value));
      const {dictionary,count}=packet;
      status.textContent=poolSize+' possible phrases · '+searches+' dictionaries searched';
      target.append(el('strong',baseline+' → '+count+' symbols · '+(baseline-count)+' saved'));
      const phrases=el('p','New entries · ');
      if (!dictionary.length) phrases.append('none');
      dictionary.forEach((word,i)=>phrases.append(i?'  +  ':'',code(word)));
      target.append(phrases);
      if (anchored!==null) target.append(el('p','Keeping '+visible(first)+' from the one-slot optimum costs '+
        anchored+' symbols. Joint choice saves '+(anchored-count)+' more.'));
      target.append(el('div','OPTIMAL PARSE  /  NEW PHRASES IN GREEN','kicker'));
      for (const parse of parses) {
        const row=el('div',undefined,'chips');
        for (const {text,macro} of parse) row.append(code(text,macro?'macro':''));
        if (!parse.length) row.append(el('small','Empty row'));
        target.append(row);
      }
      design=packet;
    } catch (e) {
      status.textContent=e.message;
      target.textContent='Shorten the corpus or reduce the slot budget. No row has been truncated.';
    }
    $('saveInvent').disabled=!design;
  }
  for (const [title,text] of [
    ['Greedy trap',$('corpus').value],['LaTeX','\\pi_i\n\\pi_j\n\\pi_k'],['Chemistry','H₂O\nH₂O₂\nH₂SO₄'],
    ['Languages','नमस्ते\nनमस्कार\nनमक'],['Emoji','👩🏾‍🔬\n👩🏾‍🚀\n👩🏾‍💻']
  ]) $('inventExamples').append(button(title,()=>{ $('corpus').value=text; $('slots').value='2'; search(); }));
  $('corpus').oninput=$('slots').onchange=search;
  $('saveInvent').onclick=()=>download(design,'Invent');
  search();
  return {clearTrace,offline,receive,run};
};
