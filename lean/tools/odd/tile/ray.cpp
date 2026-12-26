// Heuristic proposal only. State (a,b) stores two centred widths.
// A move p,q appends c=p-t-a-b, d=a+q-p, e=b+1-q and
// transports the state to (d,e). Only one incoming tag is retained.
// rays.py checks every contact independently before exporting to Lean.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <functional>
#include <vector>
using namespace std;
int L,H,t,D,M;
int slope(int x,int y){
    int u=2*x+y,v=x+2*y,w=y-x;
    return ((u<0)^(v<0)^(w<0)?-1:1)*min({abs(u),abs(v),abs(w),M});
}
int delta;

bool ok(int x,int y,int z,int p,int q,int w){
    int lo=L,hi=H;
    auto le=[&](int k,int s){ // k*r>=s
        if(k>0)lo=max(lo,(s+k-1)/k);
        else if(k<0) hi=min(hi,s/k);
        else if(s>0)hi=-1;
    };
    le(t,1-min({x,y,z,p-t-x-y,w-t-y-z}));le(2*p-t,x);le(2*q-t,y);le(2*w-t,z);
    le(2*p*q-t*(p+q),x*q+y*p);le(2*q*w-t*(q+w),y*w+z*q);
    int cst=slope(x,y)-slope(y,z);
    for(int i=0;i<=hi-lo;++i){
        int r=cst>0?hi-i:lo+i;
        auto c=[&](int a,int b,int u,int f,int g,int h){
            int Y=b+r*t;
            int k=2*r-(Y-1)/g-1;
            return k>=0 && Y+max(0,a+r*t-k*f)+max(0,u+r*t-k*h)<=(2*r-k)*g;
        };
        if(c(x,y,z,p,q,w)&&c(p-t-x-y,x,y,10000,p,q)&&c(y,z,w-t-y-z,q,w,10000)){delta+=r*cst;return true;}
    }
    return false;
}
struct Node{ int c=1000000000,p=0,q=0;};
int main(int argc,char**argv){
    if(argc!=7)return 2;
    D=atoi(argv[5]); M=atoi(argv[6]);
    if(D<1||D>1000||M<1||M>10000)return 2;
    t=atoi(argv[1]);L=atoi(argv[2]);H=atoi(argv[3]);
    int n=t*H;
    int Q=atoi(argv[4]);
    if((t!=8&&t!=9)||L<42||H>260||L>H||Q<2||Q>32)return 2;
    vector<Node> T((2*n+1)*(n+1));
    auto at=[&](int a,int b)->Node&{assert(-n<=b&&b<=n && -n<=a&&a<=0);return T[(n+b)*(n+1)+(n+a)];};
    auto step=[&](int a,int b,int p,int q,int prev,bool first){
        int c=p-t-a-b,d=a+q-p,e=b+1-q;
        if(d<=-n||d>=(2-t)*L+1||e<=-n)return;
        delta=0;
        if(!ok(b,c,d,p,q,1))return;
        if(d==e && !ok(c,d,e,q,1,1))return;
        if(!first&& !ok(1-t-a-b,a,b,at(a,b).q,1,p))return;
        if(!first&&!ok(a,b,c,1,p,q))return;
        int cost=prev+D*(q-t)-delta; if(at(d,e).c>cost)at(d,e)={cost,p,q};
    };
    for(int i=1;i<n;i++)for(int p=t;p<=Q;p++){
        int a=p-t-2*i;
        if(-n<a&&a<0)step(a,i,p,p,-D*i,true);
    }
    int cnt=0,best=99999;
    for(int b=n;b>-n;b--){
        for(int a=1-n;a<=(2-t)*L;a++){
            auto v=at(a,b);
            if(!v.p)continue;
            cnt++;
            if(a==b){
                best=min(best,v.c);
                if(v.c<0){
                    vector<pair<int,int>> path;
                    int A=a,B=b;
                    while(at(A,B).p){
                        auto h=at(A,B);
                        path.emplace_back(h.p,h.q);
                        A+=h.p-h.q;B+=h.q-1;
                    }
                    reverse(path.begin(),path.end());
                    cout<<"result "<<t<<" "<<L<<" "<<H<<" "<<B<<" "<<v.c<<endl;
                    for(auto e:path)cout<<e.first<<","<<e.second<<" ";
                    cout<<endl;return 0;
                }
            }
            for(int p=2;p<=Q;p++)for(int q=2;q<=Q;q++)step(a,b,p,q,v.c,false);
        }
    }
    cerr<<"best "<<best<<" visited "<<cnt<<endl;
}
