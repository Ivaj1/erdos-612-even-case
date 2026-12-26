// Convert a decompressed R12 or V14 witness into indexed rows for the Lean kernel.
// The data and every hint emitted here are untrusted.  No C++ verdict is imported.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <fstream>
#include <string>
#include <stdexcept>
using namespace std;
using Z = long long;
constexpr int N=2848, U=36;
struct Cell {
    int j,i,k,h,s,e=0;
    array<int,37> g{},y{};
};
int readle(istream &in,int bytes){
    int z=0;
    for(int b=0;b<bytes;b++){int x=in.get(); if(x<0)throw runtime_error("EOF");z+=x<<(8*b);}
    return z;
}
void put(ostream &o,int z,int n){
    for(int i=0;i<n;i++){o.put(z&255); z>>=8;}
    if(z||!o)throw runtime_error("write");
}
int main(int argc,char**argv){
    int t,m,J;
    string tag;
    if(argc!=3||!(cin>>tag>>t>>J>>m)||cin.get()!=10||(tag!="R12"&&tag!="V14")||(t!=8&&t!=9)||m<=0||m>=1000000)throw runtime_error("input");
    ifstream vv(argv[1],ios::binary);
    vector<int> v(N*N),who(2*N*N,-1);
    for(int i=0;i<=N/3;i++)for(int j=i;2*j<=N-i;j++)v[i*N+j]=readle(vv,3)&8388607;
    if(vv.peek()!=EOF)throw runtime_error("trailing vertices");
    auto plane=[&](int i,int j){
        int k=N-i-j;
        if(i==j||i==k||j==k)return 7000000;
        if(i<j)return j<k?v[i*N+j]:i<k?14000000-v[i*N+k]:v[k*N+i];
        return i<k?14000000-v[j*N+i]:j<k?v[j*N+k]:14000000-v[k*N+j];
    };
    vector<Cell> c(m);
    vector<array<int,37>> res(1);
    auto id=[&](int j,int l)->int&{return who.at(2*N*j+l);};
    for(int a=0;a<m;++a){
        Cell&r=c[a]; r.j=readle(cin,2); r.i=readle(cin,2); r.h=readle(cin,1); r.s=readle(cin,1);
        r.k=N-r.j-r.i-r.h*(1+r.s);
        if(r.k<0||r.h==0||r.h>16||r.s>1)throw runtime_error("geometry");
        for(int w=1;w<U;w++) r.g[w]=readle(cin,3);
        for(int w=1;w<U;w++) r.y[w]=readle(cin,2);
        if(*max_element(r.y.begin(),r.y.end()))r.e=res.size(),res.push_back(r.y);
        for(int x=0;x<r.h;++x)for(int y=0;y<r.h;++y)for(int b=0;b<=1;++b){
            int z=r.h*(1+r.s)-1-b-x-y;
            if(z<0||z>=r.h)continue;
            auto &k=id(r.j+x,2*(r.k+y)+b);
            if(k!=-1)throw runtime_error("overlap");
            k=a;
        }
    }
    if(cin.peek()!=EOF||res.size()>=16384)throw runtime_error("length");
    ofstream out(argv[2],ios::binary);
    Z q=t==8?4100:37000, R=t==8?1050000:14000000;
    if(tag=="V14")q=100000000,R=t==8?25878393710LL:37783962540LL;
    Z rad=q+36, shift=3*(rad+36)+1;
    auto cap=[&](Z b,Z z,Z x){return max(5696*b/(3*t),
        (17088LL*R*b+2848*shift*z+8544*rad*x)/(9LL*t*R+3*shift));};
    put(out,m,4);put(out,res.size(),4);
    for(auto &r:c){
        int j=r.j+r.s*(r.h-1), k=r.k, i=N-1-j-k-r.s;
        auto&p=c.at(id(i,2*j+r.s));
        for(int w=1;w<U;w++)put(out,r.g[w],3);
        for(int w=1;w<U;w++){
            int u=1;
            while(u<U && r.i*w+r.j*u+r.s*r.h*min(u,w)>cap(u*w,u+w,max(u,w)))++u;
            put(out,p.g[u],3);
        }
        int d=65536+plane(j+r.s,k+1)-plane(j+r.s,k);
        if(d<0||d>=131072)throw runtime_error("slope");
        put(out,d+(r.e<<17),4);
    }
    for(auto&a:res)for(int w=1;w<U;w++)put(out,a[w],3);
    int seg=0;
    for(int j=0;j<N;j++){
        vector<int> b{0};
        for(int l=0;l<2*(N-j)-1;l++){
            int a=id(j,l);
            if(a<0)throw runtime_error("hole");
            if(l>0&&a!=id(j,l-1))b.push_back(l);
            put(out,a,3);
        }
        b.push_back(2*(N-j)-1); seg+=b.size()-1;
        put(out,b.size()-1,2);
        for(int x:b)put(out,x,2);
    }
    // One bit per internal node of the dyadic division of a sorted root.
    for(int i=0;i<60;++i)for(int l=0;l<178-3*i;++l){
        int j=i+l/2,s=l%2,k=177-i-j-s;
        array<unsigned,11> flags{};
        auto walk=[&](auto self,int r,int x,int y,int z,int b,int h)->void{
            if(x>y||y>z||h==1)return;
            int a=id(x+(h-1)*b,2*y+b);
            if(c[a].h==h)return;
            flags[r/8]|=1u<<(r%8);
            int e=h/2,u=(1-b)*e,w=b*e;
            self(self,4*r+1,x+u,y+w,z+w,b,e);
            self(self,4*r+2,x+w,y+u,z+w,b,e);
            self(self,4*r+3,x+w,y+w,z+u,b,e);
            self(self,4*r+4,x+w,y+w,z+w,1-b,e);
        };
        walk(walk,0,16*i,16*j,16*k,s,16);
        for(int x:flags)put(out,x,1);
    }
    cerr<<"t="<<t<<" J="<<J<<" records="<<m<<" runs="<<seg<<" nonzero="<<res.size()-1<<" bytes="<<out.tellp()<<endl;
}
