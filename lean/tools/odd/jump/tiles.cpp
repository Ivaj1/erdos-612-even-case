// Aligned dyadic subqueries. A leaf represents one adjusted increment.
// Internal nodes are interned by the entire ordered pair, never a hash alone.
#include <deque>
#include <unordered_map>
#define MEASURE_REUSE
struct Rec {int n,delta,lo,hi;};
struct Tiles {
    deque<Rec> memo={{0,0,0,0}};
    unordered_map<uint64_t,int> id;
    int64_t queries=0,pieces=0,join=0;
    static Rec combine(Rec a,Rec b){
        return {a.n+b.n,a.delta+b.delta,min(a.lo,a.delta+b.lo),max(a.hi,a.delta+b.hi)};
    }
    template<class F> int build(F &f,int x,int n,int c){
        int i=0,j=0;
        uint64_t key;
        if(n==1)key=(1ULL<<63)|uint32_t(f(x+1)-f(x)-c);
        else{
            i=build(f,x,n/2,c);
            j=build(f,x+n/2,n/2,c);
            key=(uint64_t(i)<<32)|uint32_t(j);
        }
        assert(memo.size()<(1u<<30));
        auto v=id.emplace(key,int(memo.size()));
        if(!v.second)return v.first->second;
        int delta=f(x+n)-f(x)-c*n;
        if(n==1)memo.push_back({1,delta,min(0,delta),max(0,delta)});
        else memo.push_back(combine(memo[i],memo[j]));
        assert(memo.back().n==n && memo.back().delta==delta);
        return v.first->second;
    }
    template<class F> Rec decompose(F& f,int x,int h,int shift,int c){
        ++queries;
        Rec r=memo[0];
        int start=x;
        while(x<h){
            int a=x+shift;
            assert(a>0);
            int n=a&-a;
            while(n>h-x)n/=2;
            int i=build(f,x,n,c);
            ++pieces;
            join+=x>start;
            r=combine(r,memo[i]);
            x+=n;
        }
        assert(r.n==h-start);
        return r;
    }
    template<class S,class D>
    void check(S& src,D& dst,int x,int h,int z,int p,int q,int w,int c,int which,int top,int bot){
        auto s=decompose(src,x,h,0,c),d=decompose(dst,x,h,w-q,c);
        assert(src(x)-c*x+s.lo==bot && dst(x)-c*x+d.hi==top);
    }
    void report(int a,int b,int64_t words,int64_t cells){
        cout<<a<<","<<b<<","<<words<<","<<cells<<","<<queries<<","<<pieces<<","<<join<<","<<memo.size()<<"\n";
    }
};
