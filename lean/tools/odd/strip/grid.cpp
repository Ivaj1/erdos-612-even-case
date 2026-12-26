// Integer block search and certificate verifier for Odd.Strip. C++17.
// The final read-only pass is independent of convergence of the search.
// No SIMD intrinsics, floating-point decisions or unchecked arithmetic shifts.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;

struct Span {
    int l = 100000000, h = -1;
    void add(int b, int c) { l = min(l,b); h = max(h,c); }
};
struct Job {int k,l,h,shift,cost;};
struct Row {
    int first, last;
    vector<int> data;
    vector<Job> jobs;
    int *at(int j) { return data.data() + (j-first+8); }
    int length() const { return max(0,last-first+1); }
};

struct Grid {
    int r, upper, d, M, H, E, A, B, C;
    vector<Row> rows;
    int64_t cells = 0, strips = 0, tests = 0;
    Grid(int r0, int r1, bool cheap=false) : r(r0), upper(r1), d(27*upper-9), M(d/2),
        H(14*upper-10), E(M+128), A(85*r/100), B(43*r/100), C(23*r/100), rows(2*E+1) {
        if(cheap)return;
        for(int i=-E;i<=E;++i) {
            Row &row=rows[i+E];
            row.first=max(1,1-i);
            row.last=min({(H-i)/2,(d-1-2*i)/3,(d-1-i)/3});
            row.data.resize(row.length()+16,-1000000000);
            for(int j=row.first;j<=row.last;++j)
                *row.at(j)=-amount(i,j);
            cells+=row.length();
        }
    }
    int amount(int i,int j) const {
        int x=i+j;
        int depth2=min({2*(14*r-9-x-j),27*r-9-2*x-j,27*r-9-x-2*j});
        return r*max(0,depth2-34)/16;
    }
    // A range of z values with constant lower bounds. The endpoint prediction
    // is heuristic. The affine guards below verify both inequalities over the
    // entire range, including the switch of which lower bound is used.
    template<bool check,bool boundsOnly=false> void generate() {
        for(int u=-M;u<=M;++u) for(int q=7;q<=36;++q) {
            int den=(2*q-27)*(q>=14?upper:r)+9+u-q;
            int h=min({(H-u+q-1)/2,(d-2-2*u+q)/3,(d-2-u+q)/3});
            int j=max({1,1-u,(2-den)/2});
            assert(j==max(1,1-u)||den+2*(j-1)<=0);
            while(j<=h) {
                int end=h;
                auto val=[&](int v){
                    return min(110,max({1,q+1-(u-v+j),(q*(v+j)+den+2*j-1)/(den+2*j)}));
                };
                auto next=[&](int v,int p) {
                    int z=u-v;
                    if(p<110&&2*p<q)end=min(end,(p*den-q*v)/(q-2*p));
                    if(p>1&&2*(p-1)>q) {
                        int b=2*(p-1)-q;
                        int pt=max(q+2-p-z,(q*v-(p-1)*den-1)/b+1);
                        end=min(end,pt-1);
                    } else if(p>1&&(p-1)*(den+2*j)>=q*(v+j))end=min(end,q+1-p-z);
                };
                assert(den+2*j>0);
                int mp=val(u),mw=val(0);
                next(u,mp);next(0,mw);
                assert(j<=end&&end<=h);
                if constexpr(check) {
                    auto guard=[&](int v,int m) {
                        assert(1<=m&&m<=110);
                        assert(m+u-v+j>=q+1);
                        if(m<110) {
                            assert(m*(den+2*j)>=q*(v+j));
                            assert(m*(den+2*end)>=q*(v+end));
                        }
                        if(m==1)return;
                        int k=max(j,q+2-m-(u-v));
                        if(k>end)return;
                        assert((m-1)*(den+2*k)<q*(v+k));
                        assert((m-1)*(den+2*end)<q*(v+end));
                    };
                    guard(u,mp);guard(0,mw);
                }
                // A minimum of 110 is already in the automatic tail.
                if(!boundsOnly&&mp<110&&mw<110) {
                    int extra=q<=13?max(0,28-q-mp-mw):0;
                    for(int s=0;s<=extra;++s)
                        strip<check>(u,j,end,mp+s,q,mw+extra-s);
                }
                j=end+1;
            }
        }
    }
    template<bool check> void strip(int u,int j,int end,int p,int q,int w) {
        int i=u+q-p+E,k=u+w-q+E;
        Row &a=rows[i], &b=rows[k];
        int off=q-p, cost=(p+q+w-27)*r+min(0,9-q);
        auto price=[&](int s){return s>=0?s*A:-s*B;};
        int ub=price(p-q)+price(w-q)-max(0,min(q-p,q-w))*(2*B-C);
        if(ub<=cost)return;
        int left=max({a.first,j-off,b.first-off}), right=min({a.last,end-off,b.last-off});
        if(left>right)return;
        if constexpr(check) {
            const int *x=a.at(left), *y=b.at(left+off);
            int diff=-1000000000;
            for(int v=0;v<=right-left;++v)diff=max(diff,y[v]-x[v]);
            assert(diff<=cost);
            strips++;tests+=right-left+1;
        } else a.jobs.push_back({k,left,right,off,cost});
    }
    // Relax lower bounds in the two orders of the difference x-L. Only
    // intervals changed since the preceding sweep need to be propagated.
    int solve() {
        generate<false>();
        vector<Span> old(rows.size()),now(rows.size());
        for(int i=E-M;i<=E+M;i++)old[i].add(rows[i].first,rows[i].last);
        for(int it=0;it<100;++it) {
            bool changed=false;
            fill(now.begin(),now.end(),Span{});
            for(int s:{1,-1}) for(int a=-M;a<=M;a++) {
                int i=s*a+E;
                Row &t=rows[i];
                if(t.length()==0)continue;
                auto improve=[&](int k,int l,int h,int shift,int fee) {
                    int b=max(l,old[k].l-shift),c=min(h,old[k].h-shift);
                    if(b>c)return;
                    int *dst=t.at(b);
                    const int *src=rows[k].at(b+shift);
                    int first=c-b+1,last=-1;
                    for(int j=0;j<=c-b;j++) {
                        int val=src[j]-fee;
                        first=min(first,val>dst[j]?j:c-b+1);
                        last=max(last,val>dst[j]?j:-1);
                        dst[j]=max(dst[j],val);
                    }
                    if(last>=0) {
                        old[i].add(first+b,last+b);now[i].add(first+b,last+b);
                        changed=true;
                    }
                };
                for(auto [k,b,c,off,fee]:t.jobs)
                    if(s*(i-k)>=0)improve(k,b,c,off,fee);
                improve(i-s,t.first,t.last,0,s>0?B:A);
                improve(i-s,t.first,t.last,s,s>0?B:A);
                if(s>0)improve(i-2,t.first,t.last,1,C);
            }
            if(!changed)return it;
            now.swap(old);
        }
        throw runtime_error("Sweep limit");
    }
    void verify() {
        // Check all prices before using any transition, including the zero
        // strips and both signs. Then prove all three lattice bounds.
        for(int i=E-M;i<=E+M;i++) {
            Row &t=rows[i];
            for(int j=t.first;j<=t.last;j++) {
                int val=*t.at(j), cap=amount(i-E,j);
                if(val < -cap || val>cap)throw runtime_error("Price bound");
            }
        }
        for(int i=E-M;i<=E+M;i++) {
            Row &t=rows[i];
            auto gradient=[&](int k,int shift,int lo,int hi) {
                Row &z=rows[k];
                int b=max(t.first,z.first-shift),c=min(t.last,z.last-shift);
                if(b>c)return;
                const int *x=t.at(b),*y=z.at(b+shift);
                int m=0,n=0;
                for(int j=0;j<=c-b;++j) {
                    int v=x[j]-y[j];m=min(m,v);n=max(n,v);
                }
                assert(lo<=m&&n<=hi);
            };
            gradient(i-1,0,-B,A);gradient(i-1,1,-B,A);
            gradient(i-2,1,-C,2*A);
        }
        generate<true>();
    }
};

int main(int argc,char**argv) try {
    if(argc!=3&&argc!=4)return 2;
    string mode=argc==3?"--run":argv[3];
    int r=stoi(argv[1]), upper=stoi(argv[2]);
    if(r<193||r>upper||upper>2999)return 2;
    if(mode=="--ranges"){
        Grid g(r,upper,true);g.generate<true,true>();return 0;
    }
    if(mode!="--run"&&mode!="--emit"&&mode!="--read")return 2;
    Grid g(r,upper);
    int sweeps=-1;
    if(mode=="--read"){
        for(auto &row:g.rows) {
            for(int j=row.first;j<=row.last;++j)
                if(!(cin>>*row.at(j)))return 2;
        }
        cin>>ws;
        if(!cin.eof())return 2;
    }else sweeps=g.solve();
    g.verify();
    if(mode=="--emit"){
        for(auto &row:g.rows) {
            for(int j=row.first;j<=row.last;++j)
                cout<<*row.at(j)<<' ';
            if(row.length())cout<<'\n';
        }
        return cout?0:1;
    }
    cout<<r<<","<<upper<<","<<g.cells<<","<<g.strips<<","<<g.tests<<","<<sweeps<<"\n";
}
catch(const exception &e) {
    cerr<<"Lattice verification failed. "<<e.what()<<"\n";
    return 1;
}
