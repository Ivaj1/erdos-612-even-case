// Count surviving frontier points after midpoint and tie-breaking tests.
// This is a profiling tool. It does not grant any graph result.
// Run via probe.py from lean/. The other mode appends this code to
// the v18 Grid implementation and measures freshly generated prices.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;

struct Box {
    int lo,hi;
    bool contains(int x) const {return lo<=x && x<=hi;}
};
int ceildiv(int n,int d) {assert(d>0);return n<0 ? n/d : (n+d-1)/d;}
int main(int argc,char **argv) {
    int a=193,b=195;
#ifdef NEW_GRID
    if(argc!=3)return 2;
    a=stoi(argv[1]); b=stoi(argv[2]);
    if(a<193 || b<a || b>458)return 2;
    Grid g(a,b);
    g.solve();
    g.verify();
    auto price=[&](int x,int z) {
        auto &row=g.rows[g.E+x-z];
        assert(row.first<=z && z<=row.last);
        return *row.at(z);
    };
#else
    if(argc!=2)return 2;
    int n=14*b;
    ifstream f(argv[1],ios::binary);
    vector<unsigned char> raw(3*n*n);
    if(!f.read(reinterpret_cast<char*>(raw.data()),raw.size()) || f.peek()!=EOF)return 2;
    auto price=[&](int x,int z) {
        assert(0<x && x<n && 0<z && z<n);
        int j=3*(x+n*z);
        assert(raw[j+2]&128);
        return (int(raw[j])+256*raw[j+1]+65536*(raw[j+2]&3))-131072;
    };
#endif
    int64_t slots=0,fronts=0,strict=0,longer=0,hz=0,hv=0,four=0,equal=0,bands=0,rows=0,pad=0;
    int W=14*b;
    auto hiLit=[&](int u){return min({W-10-u,27*b-10-2*u,(27*b-10-u)/2});};
    for(int q=7;q<=36;++q)for(int p=1;p<=109;++p)for(int w=1;w<=109;++w) {
        if(q>=14 && max(p,w)>q)continue;
        int F=q<=13 ? 28-q:0;
        int m=p+w;
        int cap=85*(max(0,p-q)+max(0,w-q))+43*(max(0,q-p)+max(0,q-w))-63*min(max(0,q-p),max(0,q-w));
        int budget=a*(m+q-27)-max(0,q-9);
        if(m<F || a*cap<=100*budget)continue;
        int K=(2*q-27)*(q<=13?a:b)+9-q;
        int D=max(0,W+q-10-max(p,w)+K);
        if(m<q)D=min(D,q*max(0,K)/(q-m));
        if(q<=13 && m>F && m>q+2)D=min(D,q*(-K)/(m-q-2));
        int L=m>q ? q*max(0,-K)/(m-q):0;
        if(L>D)continue;
        auto box=[&](int u,int v) {
            int lo=max({1,q+1-u,-K-max(0,u-q)*D/q,q<=13&&m>F?(v-1)*L/q:0});
            int hi=min(W-1,v*D/q);
            if(m>F)hi=min(hi,max(q+1-u,-K+max(0,q+1-u)*D/q));
            return Box{lo,hi};
        };
        Box zs=box(p,w),xs=box(w,p);
        if(zs.lo>zs.hi)continue;
        ++bands;
        pad+=int64_t(W)*(zs.hi-zs.lo+1);
        vector<Box> span(W+1,{1,0});
        for(int z=zs.lo;z<=zs.hi;++z) {
            int H=z+K;
            int lo=max({xs.lo,max(L,1)-H,ceildiv(q*z,w)-H});
            int hi=min({xs.hi,D-H,hiLit(z+p-q),hiLit(z)-w+q});
            if(q>p) {
                if(H<0)continue;
                hi=min(hi,p*H/(q-p));
            } else if(q<p)lo=max(lo,ceildiv(-p*H,p-q));
            else if(H<0)continue;
            span[z]={lo,hi};
            if(lo<=hi)++rows;
        }
        auto step=[&](int x,int z){return price(x+w-q,z)-price(x,z+p-q);};
        for(int z=zs.lo;z<=zs.hi;++z)for(int x=span[z].lo;x<=span[z].hi;++x) {
            int den=x+z+K;
            assert(0<den && L<=den && den<=D && q*x<=p*den && q*z<=w*den);
            assert(x+w>q && z+p>q && xs.contains(x));
            ++slots;
            if(m>F && ((z+p!=q+1 && (p-1)*den>=q*x) ||
                        (x+w!=q+1 && (w-1)*den>=q*z)))continue;
            ++fronts;
            int ch=step(x,z);
            assert(ch<=budget);
            if(x>span[z].lo && x<span[z].hi && step(x-1,z)+step(x+1,z)>=2*ch)continue;
            ++hz;
            auto drop=[&](int k){return span[z-1].contains(x-k) && span[z+1].contains(x+k)
                 && step(x-k,z-1)+step(x+k,z+1)>=2*ch;};
            if(drop(0))continue;
            ++hv;
            if(drop(1)||drop(-1))continue;
            ++four;
            auto better=[&](int k,int j){
                int i=x+k,u=z+j;
                if(u<=0 || u>=W || !span[u].contains(i))return false;
                int oth=step(i,u);
                return oth>ch || (oth==ch && (k>0 || (k==0 && j>0)));
            };
            bool later=false;
            for(int j=-1;j<=1 && !later;++j)for(int k=-1;k<=1 && !later;++k)
                if(k||j)later=better(k,j);
            if(later)continue;
            ++strict;
            for(int s=2;s<=16 && !later;++s)for(int j=-s;j<=s && !later;j+=s)for(int k=-s;k<=s && !later;k+=s)
                if(k||j)later=better(k,j);
            if(later)continue;
            ++longer;
            equal+=ch==budget;
        }
    }
    cout<<a<<","<<b<<","<<bands<<","<<pad<<","<<rows<<","<<slots<<","<<fronts<<","<<hz<<","<<hv<<","<<four<<","<<strict<<","<<longer<<","<<equal<<"\n";
}
