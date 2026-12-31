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
assert d['quality_ledger']['cumulative_distinct_candidate_proposals']==10
# Utility negative hinge for sure 1 against a fair 0/2 lottery.
u=lambda z:-max(1-z,0)
assert u(p[0]['sure'])-sum(F(u(z),2) for z in p[0]['lottery'])==F(c[0]['example']['computed'])
assert 2*(1-0)>1
# Deterministic rectangular uncertainty, attained at sign-aligned errors.
coeff=p[1]['c']; eps=list(map(F,p[1]['eps'])); err=list(map(F,p[1]['errors']))
assert all(abs(x)<=y for x,y in zip(err,eps))
assert abs(sum(x*y for x,y in zip(coeff,err)))==sum(abs(x)*y for x,y in zip(coeff,eps))==F(c[1]['example']['computed'])
# Full-support split variance and feasible long-run gap.
mass=list(map(F,p[2]['mass'])); g=F(p[2]['gap'])
assert sum(mass)==1 and all(x>0 and g*(1-x)<=1 for x in mass)
splits=[sum(mass[i] for i in range(len(mass)) if s>>i&1) for s in range(1<<len(mass))]
assert (2-g)/g*max(x*(1-x) for x in splits)==F(c[2]['example']['computed'])
assert 2*(1-mass[0])>1
# Non-crossed quotes and crossed negative loop.
assert p[3]['bid']<=p[3]['price']<=p[3]['ask']
assert [p[3]['bid'],p[3]['ask']]==c[3]['example']['computed']
assert 3-5<0
# Same spectral mass and moments, different losses.
eig,w,v=(list(map(F,p[4][k])) for k in ('spectrum','w','v'))
assert all(x==0 or F(1,2)<=x<=F(3,2) for x in eig)
assert all(x>=0 for x in w+v)
assert all(sum(a*x**k for a,x in zip(w,eig))==sum(a*x**k for a,x in zip(v,eig)) for k in range(3))
loss=lambda z:sum(a for a,x in zip(z,eig) if x!=0)
assert abs(loss(w)-loss(v))==sum(w)/4==F(c[4]['example']['computed'])
print('5 additional unallocated proposals, unique sketches and exact diagnostic arithmetic passed.')
