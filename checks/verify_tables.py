"""Recompute the finite inputs of Sections 6 and 7 directly from main.tex. Python 3.10+."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import sys, re
if not __debug__: raise SystemExit('Enable assertions.')
tex=Path(sys.argv[1]).read_text(encoding='utf8')
blocks=re.findall(r'\\begin\{verbatim\}\n(.*?)\\end\{verbatim\}',tex,re.S)
table={}
for line in blocks[0].splitlines():
    tag,width,*seq=line.split()
    g,r=map(int,tag.split('.')); w=int(width); sides=list(map(int,seq))
    assert len(set(sides))==len(sides)==27 and 0<min(sides)<=max(sides)<w<610
    floor=[0]*w
    for k in sides:
        y=min(floor); x=floor.index(y)
        assert floor[x:x+k]==[y]*k
        floor[x:x+k]=[y+k]*k
    assert floor==[w]*w
    table[g,r]=(w,sides)
X=2**19; U=3*X//2
prime=bytearray([1])*(U+1);prime[:2]=bytes(2)
for i in range(2,888):
    if prime[i]:prime[i*i::i]=bytes((U-i*i)//i+1)
assert len(table)==len(set(w for w,_ in table.values()))==24 and all(prime[w] for w,_ in table.values())
def children(p,a,limit):
    b=p-a
    if not 0<a<b<X:return []
    c=[a,b]
    while a:
        q,v=divmod(b,a)
        if len(c)+2*q>limit:return []
        c.extend([a]*(2*q)); a,b=v,a
    assert sum(t*t for t in c)==p*p
    return c
ordinary=[]
for p in range(527754,632082):
    if not prime[p]:continue
    for i in range(32):
        a=38196601125*p//10**11+i
        if children(p,a,90):
            ordinary.append((p,a));break
assert (len(ordinary),ordinary[0],ordinary[-1])==(7833,(527789,201597),(632081,241433))
pairs=set()
def visit(b,a):
    if a+b>U or b>=X:return
    if a+b>632081 and prime[a+b]:pairs.add((a+b,a))
    for q in range(1,5):visit(q*b+a,b)
visit(144,89)
assert len(pairs)==7659
fixed={}
for line in tex.split('Child side $t$')[1].split(r'\bottomrule')[0].splitlines():
    if not re.match(r'^\d',line):continue
    vals,*cols=line.split('\\')[0].split('&')
    for v in vals.split(','):
        for g,col in enumerate(cols,1):fixed[g,int(v)]=list(map(int,col.split(',')))
def allowed(g,c):
    seen=[set() for _ in range(9)]
    for t,n in sorted(Counter(c).items()):
        if t<144: assert len(fixed[g,t])==n
        for j in range(n):
            for r in ([fixed[g,t][j]] if t<144 else range(1,9)):
                w,row=table[g,r]
                prod={t*v for v in row}
                if t%w and prod.isdisjoint(seen[r]):
                    seen[r].update(prod);break
            else:return False
    return True
used=set();accepted=[]; count=0
for g in range(1,4):
    lengths=[]; mult=[]
    for p,a in sorted(pairs):
        if p in used:continue
        c=children(p,a,160)
        if not c or not allowed(g,c):continue
        used.add(p);accepted.append((p,a));count+=len(c)
        lengths.append(len(c));mult.append(max(Counter(c).values()))
        if len(lengths)==90:break
    assert len(lengths)==90
    a,b=accepted[-90],accepted[-1]
    assert f'{g} & {a[0]}, {a[1]} & {b[0]}, {b[1]} & {max(lengths)} & {max(mult)}' in tex
    print(g,a,b,max(lengths),max(mult))
digest=sha256(''.join(f'{p} {a}\n' for p,a in accepted).encode()).hexdigest()
assert count==16790 and len(used)==270 and digest==blocks[1].strip()
print('24 dissections, 7833 ordinary cuts, 7659 terminal candidates, 270 terminal cuts,',count,'terminal children')
print(digest)
