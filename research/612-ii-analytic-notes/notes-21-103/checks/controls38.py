"""Short examples. No classification data or optimizer is required."""
data={"10":[{"X":69,"end":69,"k":11,"h":42,"c":-2,"tps":[[11,17,2],[9,17,4],[7,17,5],[6,16,8],[3,18,8],[2,17,11]]},{"X":63,"end":63,"k":11,"h":37,"c":-12,"tps":[[9,18,2],[8,17,4],[6,17,6],[4,17,8],[2,18,9]]}],"11":[{"X":86,"end":86,"k":12,"h":53,"c":-8,"tps":[[11,17,2],[9,18,3],[7,18,4],[6,17,6],[4,18,7],[3,18,9],[2,17,11]]},{"X":62,"end":62,"k":12,"h":36,"c":-6,"tps":[[10,17,2],[8,17,4],[5,18,5],[4,17,8],[2,17,10]]}],"13":[{"X":69,"end":64,"k":15,"h":38,"c":-3,"tps":[[10,17,2],[8,17,3],[5,18,5],[4,18,6],[2,18,8]]},{"X":102,"end":102,"k":15,"h":63,"c":-8,"tps":[[13,16,1],[11,17,2],[9,17,3],[7,18,4],[6,17,6],[4,18,7],[3,17,9],[2,17,11],[1,16,13]]},{"X":64,"end":69,"k":17,"h":38,"c":-3,"tps":[[8,18,2],[6,18,4],[5,17,6],[3,18,7],[2,17,10]]}],"14":[{"X":98,"end":82,"k":16,"h":54,"c":-4,"tps":[[13,16,1],[10,17,2],[9,17,3],[6,18,4],[4,19,5],[3,19,7],[2,18,9]]},{"X":100,"end":98,"k":15,"h":60,"c":-10,"tps":[[13,16,1],[10,17,2],[10,16,3],[8,17,4],[5,18,5],[4,17,7],[4,16,10],[2,17,10],[1,16,13]]}],"15":[{"X":127,"end":123,"k":15,"h":78,"c":-8,"tps":[[13,16,1],[13,16,2],[10,17,2],[8,18,3],[7,18,4],[6,17,6],[5,17,7],[3,19,7],[2,18,9],[2,16,12],[1,16,13]]},{"X":103,"end":113,"k":14,"h":66,"c":-6,"tps":[[11,17,2],[11,16,2],[7,19,3],[6,18,4],[4,19,5],[3,18,7],[3,16,11],[2,16,12],[1,17,12]]}]}
def ck(a,r,t):
 d=t*(3*r-1);n=len(a)
 u=[a[i-1]+a[i]+a[(i+1)%n]-d for i in range(n)]
 if min(u)<=0 or min(a)<1 or max(a)>2*d:return []
 k=[(x-1)//s+1 for x,s in zip(a,u)]
 return [(i,x,u[i],k[i],x+sum(max(0,a[j]-(2*r-k[i])*u[j]) for j in [i-1,(i+1)%n])-k[i]*u[i]) for i,x in enumerate(a)]
def OK(A,r,t):
 Q=ck(A,r,t)
 return bool(Q) and all(k<=2*r and v<=0 for _,x,u,k,v in Q)
def shifted(A,j):return [v+10*j for v in A]

def arcs(r,records):
    a=[];cost=0
    for i,row in enumerate(records):
        x=row["X"];b=5
        assert min(x,row["end"])>=61 and 2*max(x,row["end"])<=30*r-14
        a.append(b)
        qsum=0
        for p,q,w in row["tps"]:
            y=30*r-10+p-x-b;z=b+q-p
            a.extend((x,y,z))
            x+=w-q;b=z;qsum+=q-10
        assert x==5 and b==row["end"] and qsum==row["h"]
        assert row["c"]==14*qsum-5*(row["X"]+b-2*r)
        cost+=row["c"]
        assert row["k"]>=1
        if i==0: assert b+14 < 16*((r+6)//2)-r
        for _ in range(row["k"]):
            a.extend((5,30*r-14-b,b+14))
            b+=14
        assert b+records[(i+1)%len(records)]["X"]==30*r-14
    assert OK(a,r,10) and OK(a[::-1],r,10)
    assert cost==14*(sum(a)-10*r*len(a))==-14
    bad=[(i,s,k,e) for i,x,s,k,e in ck([x+r for x in a],r,11) if e>0 or k>2*r]
    assert bad
    print("r",r,"length",len(a),"sum",sum(a),"delta",-1,"costs",[e["c"] for e in records],"shift to 11 fails at",bad[0])
    return a
for r in (10,11,13,14,15):
    a=arcs(r,data[str(r)])
    d=30*r-10
    h=5
    x=15*r-7
    # cut just after 0,1, before 2. One period of the inner path is
    # B[2],B[3],...,B[N-1],B[0],B[1].  B[0:4] has been raised.
    def run(k):
        b=4*[2*d]+a[4:]+(k-1)*a
        return [h,x,2*d,2*d]+b[2:]+b[:2]+[2*d,2*d,x]
    for k in (3,4):
        w=run(k); u=ck(w,r,10)
        assert OK(w,r,10)
        assert u[0][2:4]==(1,h)
        assert u[1][2:4]==u[-1][2:4]==(x+d+h,1)
        assert u[3][2:4]==u[4][2:4]==(5*d,1)
        assert u[-3][2:4]==u[-4][2:4]==(5*d,1)
        g=8*d-sum(a[:4])-k+2*x+6*d-20
        assert sum(e-10 for i,b,e,m,f in u if i!=0)==3*g-2*x+2*h
        assert sum(w)-10*r*len(w)==g-(10*r-5)
    # All radius-two windows on any additional lap occur in run(4).
    k=8*d-sum(a[:4])+2*x+6*d-20-(10*r-5)+1
    assert k>=4 and sum(run(4))-10*r*len(run(4))-(k-4)==-1
    print("anchored", r, x, "copies", k, "length", k*len(a)+7,"deficit",1)
for r in (16,17,18,19,101,1000000):
    j=27*r-9;k=j%2;x=(j-13*k)//2
    assert 2*x+13*k==j and 1<=x<=2*j and j-x<=(2*r-1)*14
print("seams, balances and formulas checked")
