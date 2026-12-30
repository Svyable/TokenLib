// SPDX-License-Identifier: 0BSD
// The three indexes answer different questions. A subtag or a likely script
// never supplies an exemplar. Only explicit CLDR set members do.
(() => {
  'use strict';
  const sections = ['Main letters', 'Auxiliary letters', 'Index', 'Numbers', 'Other numbers',
    'Punctuation', 'Other punctuation', 'Name punctuation'];
  const fmt = n => n.toLocaleString('en-US');
  const node = (tag, text, cls) => {
    const e = document.createElement(tag);
    if (text !== undefined) e.textContent = text;
    if (cls) e.className = cls;
    return e;
  };
  const button = (text, fn) => {
    const b = node('button', text);
    b.type = 'button';
    b.onclick = fn;
    return b;
  };
  function field(parent, tag, id, title) {
    const label = node('label', title);
    const control = node(tag);
    control.id = id;
    label.append(control);
    parent.append(label);
    return control;
  }
  function link(parent, url, text) {
    const a = node('a', text);
    a.href = url;
    parent.append(' · ', a);
  }
  const normalizeName = text => text.toLowerCase().replaceAll('_',' ');
  const plainName = s => s.replaceAll('_',' ');
  const scriptGroups = {Jpan:['Hani','Hira','Kana'],Kore:['Hang','Hani'],Hans:['Hani'],Hant:['Hani'],
                 Latf:['Latn'],Latg:['Latn']};

  // Preserve exact text, including multiscalar sequences such as Hungarian dzs.
  function index(data) {
    const sets = data.sets.map(s=>s ? s.split(' ') : []);
    const languages = new Map(data.languages.map(([code,names,likely,macro]) => [
      code, {code,names,likely,macro,name:names.split('|')[0],locales:[]}
    ]));
    const scripts = Object.entries(data.scripts).map(([code, name])=>({
      code, label:plainName(name), search:normalizeName(code+' '+name), name
    })).sort((a,b)=>a.label<b.label ? -1 : 1);
    const locales = data.locales.map(([code, region, ...groups]) => {
      const lang = languages.get(code.split('-')[0]);
      lang.locales.push(code);
      const label = lang.name + (region ? ' · '+region : '');
      return {code, label, groups, search:normalizeName([code,lang.names,region].join(' '))};
    });
    const tags = Array.from(languages.values(), l=>({
      ...l, label:l.name, search:normalizeName(l.code+' '+l.names)
    }));
    return {locales,scripts,tags,sets};
  }

  const pageSize = 24;
  function render(root, useText, data, U, cost, traceText) {
    const idx = index(data);
    const covered = idx.tags.filter(t=>t.locales.length).length;
    const fallback = idx.tags.filter(t=>!t.locales.length && t.likely).length;
    const groups = node('div',undefined,'pair');
    const mode = field(groups,'select','langMode','Browse');
    const query = field(groups,'input','langQuery','Search the index');
    query.type='search';
    query.autocapitalize='off';
    query.spellcheck=false;
    query.maxLength=96;
    for (const [key,title] of [['locales','Locale exemplars'],['tags','Language coverage'],
                                ['scripts','Unicode scripts'],['exact','Find an exact exemplar']]) {
      mode.add(new Option(title,key));
    }
    const shortcuts = node('div',undefined,'sample');
    const availability = field(groups,'select','langCoverage','Coverage filter');
    for (const [key,label,total] of [
      ['all','All subtags',idx.tags.length],['covered','Has locale exemplars',covered],
      ['likely','Likely script only',fallback],['missing','No exemplars or likely script',idx.tags.length-covered-fallback]
    ]) availability.add(new Option(label+' · '+fmt(total),key));
    const choices = node('div',undefined,'langChoices');
    const status = node('p',undefined,'muted');
    status.setAttribute('role','status');
    status.id = 'langStatus';
    const record = field(choices,'select','langRecord','Result');
    const back = button('←',()=>list(start-100)), more = button('→',()=>list(start+100));
    back.setAttribute('aria-label','Previous 100 results');
    more.setAttribute('aria-label','Next 100 results');
    choices.prepend(back);
    choices.append(more);
    const detail = node('div',undefined,'langDetail');
    detail.id = 'langDetail';
    const info = node('details');
    info.append(node('summary','Coverage, gaps and data sources'));
    info.append(node('p','Of the '+fmt(idx.tags.length-covered)+' subtags without locale exemplars, '+fmt(fallback)+
      ' have a CLDR likely script and '+fmt(idx.tags.length-covered-fallback)+' have neither. Text in any Unicode script still works in the editor.'));
    info.append(node('p','A language subtag identifies a language or a macrolanguage. One language can have multiple regional or script variants. The index includes historical and signed languages. It excludes deprecated subtags, collections, special identifiers and private use.'));
    info.append(node('p','CLDR records commonly used characters and letter sequences. A missing item can still be valid text. Search by exact spelling to check membership without case folding or normalization. One CLDR item can span several Unicode grapheme clusters.'));
    info.append(node('p','The script view groups named Unicode characters by their primary Script property, including Common and Inherited. Shared use across writing systems is broader. A script association alone cannot establish an alphabet, translation, font support or model understanding.'));
    const sources=node('p','Pinned data');
    link(sources,'https://www.iana.org/assignments/language-subtag-registry/language-subtag-registry','IANA '+data.iana);
    link(sources,'https://cldr.unicode.org/translation/core-data/exemplars','CLDR '+data.cldr);
    link(sources,'https://www.unicode.org/Public/18.0.0/ucd/Scripts.txt','Unicode '+data.unicode);
    link(sources,'./languages-LICENSE.txt','Licenses');
    link(sources,'./language-data.json','Data');
    info.append(sources);
    root.replaceChildren(node('div','WORLD WRITING SYSTEMS','kicker'),node('h2','Languages and scripts'),
      node('p',fmt(idx.tags.length)+' language subtags · '+fmt(idx.locales.length)+' locales with exemplar sets across '+
        fmt(covered)+' subtags · '+fmt(idx.scripts.length)+' Unicode script values.'),
      groups,shortcuts,status,choices,detail,info);
    let found=[], start=0, match='', scripts=null;
    function jump(kind,term) {
      mode.value=kind;
      availability.value='all';
      query.value=term;
      search();
    }
    for (const [title,kind,term] of [
      ['Español','locales','es-MX'],['العربية','locales','ar'],['தமிழ்','locales','ta'],
      ['漢字','locales','zh-Hant'],['Find dzs','exact','dzs'],['Navajo','tags','nv'],['Jurchen','scripts','Jurc']
    ]) shortcuts.append(button(title,()=>jump(kind,term)));

    function search() {
      const type = mode.value;
      const input = query.value;
      availability.parentElement.hidden=type!=='tags';
      query.placeholder = {locales:'Arabic, es-MX, zh-Hant',tags:'Navajo or nv',scripts:'Devanagari, भ or U+092D',
        exact:'ñ, dzs or U+200D'}[type];
      match='';
      const code=/^u\+([0-9a-f]{1,6})$/i.exec(input);
      const cp=code && parseInt(code[1],16);
      const glyph=code && Atlas.scalar(cp) ? String.fromCodePoint(cp) : input;
      if(type==='scripts' && Array.from(glyph).length===1){
        const info=U.info(glyph.codePointAt(0));
        match=glyph;
        found=idx.scripts.filter(s=>info.status==='assigned' && s.name===info.script);
      } else if(type==='exact'){
        match=glyph;
        const hits = new Set(idx.sets.flatMap((xs,n)=>xs.includes(match)?[n]:[]));
        found = idx.locales.filter(l=>l.groups.some(id=>hits.has(id)));
      } else {
        const q=normalizeName(input.trim());
        const codes=[], names=[], rest=[];
        for(const item of idx[type]){
          if(type==='tags' && availability.value!=='all') {
            const kind = item.locales.length ? 'covered' : item.likely ? 'likely' : 'missing';
            if(kind!==availability.value) continue;
          }
          if(item.code.toLowerCase()===q) codes.push(item);
          else if(normalizeName(item.label)===q) names.push(item);
          else if(item.search.includes(q)) rest.push(item);
        }
        found=codes.concat(names,rest);
      }
      list(0);
    }
    function list(offset) {
      start=offset;
      const end=Math.min(start+100,found.length);
      back.disabled = !start;
      more.disabled = end===found.length;
      choices.hidden = !found.length;
      record.replaceChildren(...found.slice(start,end).map((r,i)=>new Option(r.label+' · '+r.code,String(start+i))));
      status.textContent = !found.length
        ? (mode.value==='exact' ? 'No exact match in the exemplar sets. Try a single character or a listed sequence.' : 'No matching records in this index.')
        : fmt(start+1)+'–'+fmt(end)+' of '+fmt(found.length)+(found.length===1?' match':' matches');
      show();
    }
    function show() {
      detail.replaceChildren();
      if (!found.length) return;
      const item=found[Number(record.value)];
      if (mode.value==='tags') {
        detail.append(node('h3',item.name+' · '+item.code+' · '+(item.macro?'macrolanguage':'individual language')));
        if (item.names.includes('|')) detail.append(node('p',item.names.split('|').join(' · ')));
        if (item.locales.length) {
          detail.append(node('p','Locales with CLDR exemplar data'));
          const list=node('div',undefined,'sample');
          for(const code of item.locales) list.append(button(code,()=>jump('locales',code)));
          detail.append(list);
        } else {
          detail.append(node('p','No dedicated exemplar set in this CLDR snapshot. You can still enter original text above.'));
          if (item.likely) {
            detail.append(node('p','CLDR suggests '+item.likely+' as a likely script. These links open shared Unicode inventories, without inferring this language’s letters.'));
            const list=node('div',undefined,'sample');
            for(const key of scriptGroups[item.likely] || [item.likely]) {
              list.append(button(plainName(data.scripts[key]),()=>jump('scripts',key)));
            }
            detail.append(list);
          } else detail.append(node('p','No default script for this language in the pinned CLDR data.'));
        }
      } else if (mode.value==='scripts') {
        if(!scripts) {
          scripts = new Map(idx.scripts.map(({name})=>[name,[]]));
          for(const cp of U.named()) scripts.get(U.info(cp).script).push(String.fromCodePoint(cp));
        }
        detail.append(node('h3',item.label+' · '+item.code));
        const xs=scripts.get(item.name);
        const i=match ? xs.indexOf(match) : 0;
        explore(detail,xs,i);
      } else {
        const section=field(detail,'select','langSet','Exemplar set');
        const pane=node('div');
        detail.append(pane);
        item.groups.forEach((id,i)=>{
          const xs=idx.sets[id];
          if(xs.length && (!match || xs.includes(match))) {
            section.add(new Option(sections[i]+' · '+fmt(xs.length),String(id)));
          }
        });
        section.onchange=()=>{
          const xs=idx.sets[Number(section.value)];
          const i=match ? xs.indexOf(match) : 0;
          explore(pane,xs,i);
        };
        section.onchange();
      }
    }
    function explore(target,xs,position) {
      const pane=node('div');
      target.replaceChildren();
      if (!cost) {
        target.append(node('p','Isolated token counts unavailable.'),pane);
        members(pane,xs,Math.floor(position/pageSize)*pageSize);
        return;
      }
      const filters=[
        ['All members',()=>true],
        ['Split in both',(a,b)=>a>1 && b>1],
        ['One ID only in o200k',(a,b)=>a===1 && b>1],
        ['One ID only in cl100k',(a,b)=>a>1 && b===1],
        ['One ID in both',(a,b)=>a===1 && b===1]
      ];
      const totals=[0,0], groups=filters.map(()=>[]);
      for (const s of xs) {
        const [a,b]=cost(s);
        totals[0]+=a===1; totals[1]+=b===1;
        filters.forEach(([,keep],i)=>{if (keep(a,b)) groups[i].push(s);});
      }
      target.append(node('p','Single-token members out of '+fmt(xs.length)+' · o200k_base '+fmt(totals[0])+
        ' · cl100k_base '+fmt(totals[1])+'. Each member is measured alone. Counts can change in context.'));
      const filter=field(target,'select','langCosts','Token filter');
      filters.forEach(([title],i)=>{
        const option=new Option(title+' · '+fmt(groups[i].length),String(i));
        option.disabled=!groups[i].length;
        filter.add(option);
      });
      filter.onchange=()=>members(pane,groups[Number(filter.value)],0);
      target.append(pane);
      members(pane,xs,Math.floor(position/pageSize)*pageSize);
    }
    function members(target,xs,from) {
      const page = xs.slice(from,from+pageSize);
      const nav=node('div',undefined,'line');
      const prev=button('←',()=>members(target,xs,from-pageSize));
      const next=button('→',()=>members(target,xs,from+pageSize));
      prev.disabled=!from; next.disabled=from+page.length===xs.length;
      prev.setAttribute('aria-label','Previous characters');
      next.setAttribute('aria-label','Next characters');
      nav.append(prev,node('span',fmt(from+1)+'–'+fmt(from+page.length)+' of '+fmt(xs.length)),next);
      const tiles=node('div',undefined,'langTiles'), focus=node('div',undefined,'langFocus');
      focus.setAttribute('aria-live','polite');
      function choose(text,i) {
        Array.from(tiles.children).forEach((b,n)=>b.setAttribute('aria-pressed',String(i===n)));
        const cps=Array.from(text,c=>U.info(c.codePointAt(0)));
        const desc = cps.map(d=>Atlas.u(d.cp)+' · '+d.name+' · '+plainName(d.script)).join('\n');
        const n=U.segment(text).length, bytes=Atlas.utf8.encode(text).length;
        focus.replaceChildren(node('code',desc),node('p',cps.length+' scalar'+(cps.length===1?'':'s')+
          ' · '+n+' grapheme'+(n===1?'':'s')+' · '+bytes+' UTF-8 byte'+
          (bytes===1?'':'s')),
          button('Load exact text ↑',()=>useText(text)),
          button('Find in locales',()=>jump('exact',text)));
        if (cost) {
          const [a,b]=cost(text);
          focus.insertBefore(node('p','Isolated IDs · o200k_base '+a+' · cl100k_base '+b),focus.querySelector('button'));
        }
        if (traceText) focus.append(button('Trace bytes ↑',()=>traceText(text)));
      }
      page.forEach((s,i)=>{
        const cp=s.codePointAt(0);
        const cat=U.info(cp).category;
        const label = /^(C|Z)/.test(cat) ? Atlas.u(cp) : (cat[0]==='M'?'◌':'')+s;
        const b=button(label,()=>choose(s,i));
        b.dir='auto';
        b.title=Atlas.points(s);
        b.setAttribute('aria-label',label+' '+b.title);
        tiles.append(b);
      });
      const n=Math.max(0,page.indexOf(match));
      choose(page[n],n);
      target.replaceChildren(nav,tiles,focus);
    }
    availability.onchange=search;
    query.oninput=search;
    mode.onchange=()=>jump(mode.value,'');
    record.onchange=show;
    jump('locales','es-MX');
  }

  async function loadCosts() {
    const [bin,report]=await Promise.all([fetch('./data/costs.bin'),fetch('./data/costs.json')]);
    if (!bin.ok || !report.ok) return null;
    const bytes=new Uint8Array(await bin.arrayBuffer()), data=await report.json();
    if (data.version!==UnicodeData.version || bytes.length!==0x110000 || !data.sequences ||
        data.names.join()!=='o200k_base,cl100k_base') return null;
    return s=>{
      const v=bytes[s.codePointAt(0)];
      return Object.hasOwn(data.sequences,s) ? data.sequences[s] : [v>>4,v&15];
    };
  }
  globalThis.languageIndex = index;
  globalThis.initLanguages = async (root,useText,traceText) => {
    root.textContent = 'Loading language and script indexes…';
    try {
      const [response, U, cost] = await Promise.all([fetch('./language-data.json'), UnicodeData.load(), loadCosts().catch(()=>null)]);
      if (!response.ok) throw Error('Index unavailable');
      const data=await response.json();
      if(data.unicode!==U.version) throw Error('Unicode version mismatch');
      render(root,useText,data,U,cost,traceText);
    } catch (e) {
      root.textContent='Language index unavailable. Reload to retry. '+e.message;
    }
  };
})();
