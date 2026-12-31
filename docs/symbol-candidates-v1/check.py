#!/usr/bin/env python3
"""Validate the unallocated candidate ledger and exact diagnostic arithmetic."""
from fractions import Fraction as F
from pathlib import Path
from xml.etree import ElementTree as ET
import json, re
root=Path(__file__).resolve().parent
d=json.loads((root/'candidates.json').read_text())
c=d['candidates']
assert d['status']=='unallocated-proposal-cohort' and len(c)==5
for field in ('id','name','sketch'):
    assert len({x[field] for x in c})==5
for alias in ('ascii','tex'):
    assert len({x['aliases'][alias] for x in c})==5
for x in c:
    assert x['status']=='proposal'
    assert x['unicode_codepoint'] is None and x['tokenizer_id'] is None
    assert re.fullmatch(r'svyable\.symbol\.candidate\.v1\.[a-z-]+',x['id'])
    e=x['evidence']; assert re.fullmatch(r'[0-9a-f]{40}',e['head'])
    assert f"/blob/{e['head']}/" in e['source']
    assert e['source'].startswith('https://github.com/') and e['pull_request'].startswith('https://github.com/')
    assert e['declarations'] and e['state'] in {'merged','upstream-draft'}
    assert (root/x['sketch']).is_file()
    s=ET.parse(root/x['sketch']).getroot()
    assert s.tag.endswith('svg') and s.find('{http://www.w3.org/2000/svg}desc') is not None
    assert x['id'] in (root/'index.html').read_text()
p=[x['example']['parameters'] for x in c]
# M(x,y)=x has kernel span {(0,1)} and P(x,y)=y does not vanish there.
assert p[0]['target_kernel_rank']==c[0]['example']['computed']==1
u,v=map(F,p[1]['p']),map(F,p[1]['q'])
u,v=list(u),list(v); f=list(map(F,p[1]['payoff']))
tv=sum(abs(x-y) for x,y in zip(u,v))/2
def slack(payoff):
    return (p[1]['high']-p[1]['low'])*tv-sum((x-y)*z for x,y,z in zip(u,v,payoff))
assert [slack(f),slack(f[::-1])]==c[1]['example']['computed']
assert slack([4,1])==F(-1,2)
assert p[2]['r']*(p[2]['m']-1)+1==c[2]['example']['computed']==5
assert F(p[2]['local'])<F(p[2]['global'])
scores=p[3]['scores']; cuts=sorted(set(scores))+[max(scores)+1]
traces={tuple(t<=s for s in scores) for t in cuts}
assert len(traces)==c[3]['example']['computed']==4
a,b=p[4]['fees']; ga,gb=p[4]['gains']; K=p[4]['budget']
q=F(K-a,b-a)
assert 0<=q<=1 and (1-q)*ga+q*gb==F(p[4]['target'])
assert b-K==c[4]['example']['computed']==1 and ga<F(p[4]['target'])
print('5 unallocated proposals, 5 unique sketches, exact diagnostic arithmetic passed.')
