"""New local checks for the second note. No search or certificate files."""
# Words include one large closing width, solely for testing local geometry.
def check_word(r, a):
    d, n = 27*r-9, len(a)
    u = [a[i-1] + a[i] + a[(i+1)%n] - d for i in range(n)]
    assert min(a)>0 and max(a)<=2*d and min(u)>0
    for i,x in enumerate(a):
        m=(x-1)//u[i]+1
        assert m<=2*r
        requests = sum(max(0, a[j]-(2*r-m)*u[j]) for j in (i-1,(i+1)%n))
        assert x+requests<=m*u[i]
    def lit(A,B):
        return A+B+9<14*r and max(A,B)+A+B<d
    def door(A,B):
        return 2*(7*(A+B)+5*(A-B))<=7*(27*r-38)
    data=[]
    for i in range(2,n-2,3):
        L,x,y,z,R=a[i-1:i+4]
        p,q,w=u[i:i+3]
        assert lit(x,L) and lit(R,z)
        assert q*x+p*y<=2*r*p*q and q*z+w*y<=2*r*q*w
        data.append((p,q,w,p+q+w-27,door(x,L),r*(p+q+w-27)+9-q))
    print('r',r,'triples (p,q,w,m,left door,r*cost)',data,
          'period surplus',sum(a)-9*r*n)
    assert sum(a)>9*r*n
    return data

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled')
    peak=[1548,104,115,560,115,104]
    assert check_word(29,peak)==[(5,16,5,-1,True,-36)]
    assert 3*peak[3]==56*29+56
    a=[846,1,152,283,2,139,295,3,126,307,4,113,319,5,100,328,10,86]
    d=check_word(16,a)
    assert [row[3] for row in d]==[1,1,1,1,-1]
    assert not d[0][4]
    assert sum(row[5] for row in d)==22
    # In the published t=10, r=16 word the oriented 24-triple
    # run starts at (219,5) and ends at (5,219). Only compute
    # the new cost decomposition here, without rerunning old tests.
    run=[[15,15,1],[15,15,1],[15,15,1],[15,15,1],[15,15,1],[15,15,1],[15,15,1],[11,17,1],[9,18,2],[9,17,3],[8,17,4],[6,18,5],[5,18,6],[4,17,8],[3,17,9],[2,18,9],[1,17,11],[1,15,15],[1,15,15],[1,15,15],[1,15,15],[1,15,15],[1,15,15],[1,15,15]]
    assert len(run)==24
    costs=[16*(p+q+w-30)+10-q for p,q,w in run]
    assert sum(costs[:7]+costs[-7:])==154
    assert sum(costs[7:-7])==-234
    assert sum(costs)==-80
    assert sum(q-10 for p,q,w in run)==144
    assert sum(w-q for p,q,w in run)==-214
    assert sum(q-p for p,q,w in run)==214
    print('t=10, r=16: 16 * costs of outer, inner, total',154,-234,-80)

