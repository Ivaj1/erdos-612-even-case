// Construct a potential starting from the earlier periodic surface.
// Every successful row also passes check.hpp, independently of that surface.
#include "check.hpp"
#include <chrono>
#include <fstream>
#include <string>
using namespace std;
using catalog::Certificate;
using catalog::require;
using catalog::i64;
using Clock=chrono::steady_clock;

struct Chart {
    int n,D;
    vector<int> v;
    explicit Chart(istream& in,int t) {
        int a,b,c,e;
        require(bool(in>>a>>n>>b>>c>>D>>e) && a==t && 1<=n && n<=3000 &&
                1<=D && D<=100000,"chart");
        v.resize(n*n);
        for(int &p:v)require(bool(in>>p) && 0<=p && p<=17000000,"vertex");
    }
    int at(int i,int j) const {return v[(i%n)*n+j%n];}
    int interpolate(int x,int y,int T,int K) const {
        int i=n*x/T,j=n*y/T,a=n*x%T,b=n*y%T;
        i64 h=a+b<T ? i64(T-a-b)*at(i,j)+i64(a)*at(i+1,j)+i64(b)*at(i,j+1)
            : i64(T-b)*at(i+1,j)+i64(T-a)*at(i,j+1)+i64(a+b-T)*at(i+1,j+1);
        return int(h*K/(i64(n)*D));
    }
};
void run(const Chart& grid,int r,int t,int U,int K,int L,bool emit) {
    auto start=Clock::now();
    Certificate c(r,t,U,K,L);
    const int d=c.d,R=c.R,N=R+1,T=c.T,B=2*r,M=(U-t)*L;
    const int size=N*(N+1)/2;
    vector<int> base(size),queue,prior;
    vector<catalog::byte> queued(size);
    int peak=0,rounds=0;
    i64 visits=0;
    for(int x=0;x<T;x++)for(int y=0;y<T;y++)c.H[x*T+y]=grid.interpolate(x,y,T,K);
    for(int x=1;x<=R;x++)for(int y=1;x+y<=R;y++)base[c.index(x,y)]=c.height(x,y);
    auto row=[&](int j){return c.G.data()+i64(j)*U;};
    auto bump=[&](int x,int y,int j,int w,int val){
        auto G=row(j);
        if(val<=G[w-1])return;
        require(val<=M,"budget exhausted");
        if(!queued[j])queued[j]=1,queue.push_back(x*N+y);
        peak=max(peak,val);
        for(int p=w-1;p>=0&&val>G[p];--p)G[p]=val;
    };
    for(int x=1;x<d+t-1;x++)for(int y=1;x+y<d+t-1;y++){
        int j=c.index(x,y);
        for(int w=max(x+y-d+1,y/B+1);w<t;w++){
            int z=d+w-x-y,j2=c.index(y,z);
            bump(y,z,j2,w,base[j]+(t-w)*K-base[j2]);
        }
    }
    while(!queue.empty()){
        ++rounds;
        prior.clear();swap(prior,queue);visits+=prior.size();
        for(int xy:prior){
            int x=xy/N,y=xy%N,j=c.index(x,y);
            queued[j]=0;
            auto G=row(j);
            int lim=min(U-1,t+(G[0]-1)/L);
            for(int w=max(x+y-d+1,y/B+1);w<=lim;w++){
                int p=(x*w-1)/(B*w-y);
                if(p>=U-1||G[p]==0)continue;
                int z=d+w-x-y,j2=c.index(y,z);
                bump(y,z,j2,w,G[p]+base[j]+(t-w)*K-base[j2]);
            }
        }
    }
    auto middle=Clock::now();
    auto checks=c.verify();
    auto f=c.fingerprint();
    auto end=Clock::now();
    if(emit)c.write(cout);
    ostream &out=emit?cerr:cout;
    out<<r<<","<<t<<","<<U<<","<<K<<","<<L<<","<<peak<<","<<rounds<<","<<visits<<","
       <<checks<<","<<hex<<f<<dec<<","<<chrono::duration<double>(middle-start).count()<<","
       <<chrono::duration<double>(end-middle).count()<<endl;
}
int main(int argc,char**argv)try{
    ios::sync_with_stdio(false);
    require(argc==7 || (argc==8 && string(argv[7])=="--emit"),"usage: make lo hi t U K L [--emit]");
    int lo=stoi(argv[1]),hi=stoi(argv[2]),t=stoi(argv[3]),U=stoi(argv[4]),K=stoi(argv[5]),L=stoi(argv[6]);
    require(2<=lo && lo<=hi && hi<=1024 && (argc==7 || lo==hi),"ranks");
    Chart grid(cin,t);
    for(int r=lo;r<=hi;r++)run(grid,r,t,U,K,L,argc==8);
    return 0;
} catch(const exception&e){cerr<<e.what()<<"\n";return 1;}
