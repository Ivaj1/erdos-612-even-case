from fractions import Fraction as Q

def add(*args):
    return tuple(sum(p[i] for p in args if i < len(p)) for i in range(max(map(len,args))))

def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return tuple(r)

for t in (7,8,9):
    a=Q(4,2*t-4)
    U=Q(3*t,2),Q(5*t,2)
    for L,M in [((0,),(0,)),((Q(2,3),-4),(2,-4))]:
        B=add((3*t,-t),mul((-1,),M))
        D=add((-6*t+4,2*t+4),L,M)
        F=add((3*t-a*(3*t-1),),mul((-2,-1),U),mul((0,-1),B),D)
        A=(2+a,2,1)
        disc=add(mul(mul(mul((4,),A),B),U),mul(mul((-1,),F),F))
        v=sum(c*Q(1,16)**i for i,c in enumerate(disc))
        assert min(disc[0],v)>0 and max(disc[2:])<0
        print(t,len(L),*(str(i) for i in disc),v)

for r,A,B,c in [(17,210,4,-4),(20,247,3,-25)]:
    d=27*r-9
    s=Q(d,2)-A-B
    old=Q(r-1,10)*max(0,s-Q(23,2)+max(0,Q(B,r)-2))
    new=Q(r-1,14)*max(0,s-Q(14*B,r))
    assert 2*old+c<0<2*new+c
    print(r,A,B,c,old,new,2*old+c,2*new+c)
