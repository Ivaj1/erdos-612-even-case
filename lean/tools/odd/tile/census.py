"""External scheduling audit for the two evaluated blocks and the residual
ones. The latter would need wider coordinate fields and new proofs."""
from pathlib import Path
import sys,csv
here=Path(__file__).resolve().parent
out=here.parents[3]/'out'
def interval(a,b,p,q,w):
    F=28-q if q<=13 else 0
    if p+w<F or (q>=14 and max(p,w)>q):return
    m=p+w
    K=(2*q-27)*(a if q<=13 else b)+9-q
    L=q*max(-K,0)//(m-q) if m>q else 0
    D=max(0,14*b+q-10-max(p,w)+K)
    if m<q:D=min(D,q*max(0,K)//(q-m))
    if q<=13 and m>max(F,q+2):D=min(D,q*(-K)//(m-q-2))
    if L>D:return
    l=max(1,q+1-p,-K-max(0,p-q)*D//q,(w-1)*L//q if q<=13 and m>F else 0)
    h=min(14*b-1,w*D//q)
    if m>F:h=min(h,max(q+1-p,-K+max(0,q+1-p)*D//q))
    if l>h:return
    edge=int(q>=14 and p>1)
    if edge:
        l=14*b if m>=q+2 else max(l,q+2-p,(w-1)*K//(q+2-m))
    elif q<=13 and m>F:
        if p<=q:l=max(l,-K+(q-p)*L//q)
        else:h=min(h,max(0,-K-(p-q-1)*L//q))
    return edge,max(0,h+1-l)
def calculate(a,b,A,B,C,cells):
    bands=rows=moves=high=0
    for q in range(7,37):
        lim=q if q>=14 else 109
        for p in range(1,lim+1):
            for w in range(1,lim+1):
                u,v=max(0,q-p),max(0,q-w)
                c=A*(max(0,p-q)+max(0,w-q))+B*abs(u-v)+C*min(u,v)
                if a*c+100*(27*a+max(0,q-9))<=100*a*(p+q+w):continue
                v=interval(a,b,p,q,w)
                if v is None or interval(a,b,w,q,p) is None:continue
                k,h=v
                high=max(high,p,w)
                moves+=1
                bands+=k+(h+239)//240
                rows+=k+h
    return (a,b,A,B,C,cells,2*(14*b-1)+cells*(1+(85*a//100+43*a//100>255)),moves,high,bands,rows,rows*14*b)
def main(write):
    with (out/'odd-v24/study.csv').open() as f:
        rows=[calculate(*map(int,row[:6])) for row in list(csv.reader(f))[1:]]
    file=out/'odd-v25/stripes.csv'
    header=['a','b','A','B','C','cells','stream_bytes','triples','max_excess','stripes','rows','lanes']
    if write:
        with file.open('w') as f:csv.writer(f,lineterminator='\n').writerows([header,*rows])
    with file.open() as f:
        r=csv.reader(f)
        if next(r)!=header or rows!=[tuple(map(int,j)) for j in r]:raise ValueError(file)
    for a in rows[:2]:print(a)
    for name,group in [('checked',rows[:2]),('projected',rows[2:])]:
        print(name,len(group),'blocks',
              {field:sum(row[header.index(field)] for row in group) for field in ['cells','stream_bytes','stripes','rows','lanes']},
              'largest bytes',max(row[6] for row in group))
if __name__=='__main__':main(sys.argv[1:]==['--write'])
