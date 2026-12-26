// Optional external diagnostic. Compare two ways to share range queries.
// The ordinary reader still checks every extremum and every transition.
#define MEASURE_REUSE
#include <deque>
#include <unordered_map>
struct Rec {
    int n,delta,lo,hi;
    bool requested=false;
};
struct Reuse {
    vector<vector<uint32_t>> cache;
    explicit Reuse(int W):cache(W){}
    int64_t entries=0,single=0,monotone=0,monoPoints=0;
    deque<Rec> memo={{0,0,0,0}};
    // Internal nodes key on the ordered pair of child IDs. Leaves key
    // on a tag bit and the signed adjusted increment modulo 2^32.
    // Every collision in a hash bucket still compares the entire key.
    unordered_map<uint64_t,int> id;
    void ask(int z,int x,int n,int which){
        if(n==1)++single;
        int k=0;
        while(2*(1<<k)<=n)++k;
        auto add=[&](int t){
            assert(0<t && size_t(t)<cache.size() && k<16);
            cache[z].push_back((t<<8)|(which<<4)|k);
            ++entries;
        };
        add(x);
        if(n!=(1<<k))add(x+n-(1<<k));
    }
    template<class F>
    int build(F& f,int l,int h,int c){
        if(l==h)return 0;
        int n=h-l;
        int left=-1,right=-1;
        uint64_t key;
        if(n==1)key=(1ULL<<63)|uint32_t(f(h)-f(l)-c);
        else{
            int mid=(l+h)/2;
            left=build(f,l,mid,c);
            right=build(f,mid,h,c);
            key=(uint64_t(left)<<32)|uint32_t(right);
        }
        assert(memo.size()<(1u<<30));
        auto v=id.emplace(key,int(memo.size()));
        if(!v.second)return v.first->second;
        int delta=f(h)-f(l)-c*n;
        if(n==1)memo.push_back({n,delta,min(0,delta),max(0,delta)});
        else{
            auto r=memo[left],s=memo[right];
            assert(r.n+s.n==n && r.delta+s.delta==delta);
            memo.push_back({n,delta,min(r.lo,r.delta+s.lo),max(r.hi,r.delta+s.hi)});
        }
        return v.first->second;
    }
    template<class S,class D>
    void check(S& src,D& dst,int x,int h,int z,int p,int q,int w,int c,int which,int top,int bot){
        int n=h+1-x;
        ask(z+p-q,x,n,which);
        ask(z,x+w-q,n,which);
        int i=build(src,x,h,c),j=build(dst,x,h,c);
        memo[i].requested=memo[j].requested=true;
        assert(src(x)-c*x+memo[i].lo==bot && dst(x)-c*x+memo[j].hi==top);
        bool si=true,sd=true,di=true,dd=true;
        for(int t=x+1;t<=h;++t){
            int ds=src(t)-src(t-1),dt=dst(t)-dst(t-1);
            si &= ds>=c;sd &= ds<=c;di &= dt>=c;dd &= dt<=c;
        }
        if((si||sd)&&(di||dd)){++monotone;monoPoints+=n;}
    }
    void report(int a,int b,int64_t words,int64_t cells){
        int64_t count=0,expanded=0,nonleaf=0,internal=0,tips=0,nleaf=0;
        for(auto &r:memo){
            internal+=r.n>1;
            nleaf+=r.n==1;
            tips+=r.requested;
        }
        // Two overlapping equal length windows cover each original
        // interval. Count both extrema as one record, using position,
        // row, slope selector and length as the key.
        for(auto& v:cache){
            sort(v.begin(),v.end());
            v.erase(unique(v.begin(),v.end()),v.end());
            count+=v.size();
            vector<vector<unsigned>> active(16);
            for(unsigned i:v)active[i&15].push_back(i>>4);
            for(int k=15;k>=0;--k){
                auto& ls=active[k];
                sort(ls.begin(),ls.end());
                ls.erase(unique(ls.begin(),ls.end()),ls.end());
                expanded+=ls.size();
                if(k){
                    nonleaf+=ls.size();
                    for(unsigned u:ls){
                        active[k-1].push_back(u);
                        active[k-1].push_back(u+(1u<<(k+3)));
                    }
                }
            }
        }
        assert(single%2==0 && internal+nleaf+1==(int64_t)memo.size());
        cout<<a<<","<<b<<","<<words<<","<<cells<<","<<single/2<<","<<entries<<","<<count<<","
            <<expanded<<","<<nonleaf<<","<<monotone<<","<<monoPoints<<","<<tips<<","<<nleaf
            <<","<<internal<<","<<memo.size()<<"\n";
    }
};
