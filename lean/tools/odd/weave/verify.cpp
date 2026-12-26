// Standalone finite check for Odd.Vary.Valid. No search, input tiling,
// adjacency lists, interpolated heights or LP solver are needed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Z=int64_t;
constexpr int n=2848, U=36;
using Labels=array<int,U+1>;
static void require(bool b,const char *s) {if(!b)throw runtime_error(s);}
static int read_le(istream& f,int nbytes){
    int x=0;
    for(int k=0;k<nbytes;++k){
        int a=f.get();require(a>=0,"early EOF");
        x+=a<<(8*k);
    }
    return x;
}
// The packed rows of Joint.T{8,9}.vals, before the shift by 24*i.
// Adaptive.V uses the centre on ties and reflects an odd permutation.
int main(int argc,char** argv) try {
    ios::sync_with_stdio(false);
    int t,J,m;
    string tag;
    require(argc==5 && bool(cin>>tag>>t>>J>>m) && cin.get()=='\n' &&
        tag=="V14" && (t==8 || t==9) && t==stoi(argv[1]) &&
        J==stoi(argv[3]) && 36<=J && J<=600 && 0<m && m<1000000,"parameters");
    // Plan.s chosen to leave only one unit of mandatory credit away from w=t.
    Z Q=100000000, start=t==8?25878393710LL:37783962540LL;
    ifstream prices(argv[4]);
    int tin,jin,count;
    require(bool(prices>>tin>>jin>>count) && tin==t && jin==J && count>=0,"prices");
    Z radius=Q+36, shift=3*(radius+36)+1;
    int budget=(36-t)*33423;
    auto cap=[&](Z b,Z z,Z v){
        return int(max(5696*b/(3*t),
            (Z(17088)*start*b+2848*shift*z+8544*radius*v)/(9*t*start+3*shift)));
    };
    vector<int> P(n*n);
    ifstream f(argv[2],ios::binary);
    require(bool(f),"open vertices");
    for(int x=0;x<=n/3;++x)for(int y=x;y<=(n-x)/2;++y)
        P[x*n+y]=read_le(f,3)&8388607;
    require(f.peek()==EOF,"trailing vertices");
    auto plane=[&](int i,int j){
        i%=n;j%=n;
        int k=n-i-j;
        require(k>=0,"outside triangle");
        if(i==j||j==k||i==k)return 7000000;
        if(i<j) {
            if(j<k)return P[i*n+j];
            if(i<k)return 14000000-P[i*n+k];
            return P[k*n+i];
        }
        if(i<k)return 14000000-P[j*n+i];
        if(j<k)return P[j*n+k];
        return 14000000-P[k*n+j];
    };
    vector<int> which(2*n*n,-1),rise(2*n*n);
    vector<Labels> G(m),Y(m);
    Z triangles=0;
    for(int a=0;a<m;++a){
        int j=read_le(cin,2),i=read_le(cin,2),h=read_le(cin,1),s=read_le(cin,1);
        int k=n-i-j-h*(1+s);
        require(s<=1&&h>=1&&h<=16&&k>=0,"leaf");
        for(int w=1;w<U;++w){
            int v=read_le(cin,3);
            require(v<=budget && (w==1||G[a][w-1]>=v),"label bounds or order");
            G[a][w]=v;
        }
        for(int w=1;w<U;w++)Y[a][w]=read_le(cin,2);
        // G[36] is zero by definition of this encoding.
        for(int x=0;x<h;++x)for(int y=0;y<h;++y)for(int b=0;b<=1;++b){
            int z=h*(1+s)-1-b-x-y;
            if(z<0 || z>=h)continue;
            int p=2*n*(j+x)+2*(k+y)+b;
            require(which.at(p)==-1,"overlap");
            which[p]=a;
            ++triangles;
        }
    }
    require(cin.peek()==EOF && triangles==n*n,"coverage or trailing bytes");
    for(int j=0;j<n;++j)for(int l=0;l<2*(n-j)-1;++l){
        int p=2*n*j+l;
        require(which[p]>=0,"hole");
        int S=65536+plane(j+l%2,l/2+1)-plane(j+l%2,l/2);
        require(33423<=S&&S<=131071,"slope");
        rise[p]=S;
    }
    Z local=0,extra=0;
    int joint[U][U]{},single[U]{},credit[U]{},toll[U]{};
    for(int w=1;w<U;++w){
        for(int u=1;u<U;++u)joint[w][u]=cap(u*w,u+w,max(u,w));
        single[w]=cap(w,1,1);
        int d=w-t;
        int loss=budget-d*(d<0?131071:33423);
        require(bool(prices>>credit[w]>>toll[w]) && 0<=credit[w] && credit[w]<=30000 &&
                0<=toll[w] && toll[w]<=2000000,"invalid price");
        require(credit[w]>=(loss*abs(d)+Q-1)/Q,"credit");
    }
    for(int j=0;j<n;++j)for(int l=0;l<2*(n-j)-1;++l){
        int p=2*n*j+l, i=n-1-j-l/2-l%2;
        auto &prev=G.at(which.at(2*n*i+2*j+l%2));
        for(int w=1;w<U;++w)if(j<=single[w]){
            // Previous labels decrease in u. The first admitted u
            // maximizes the left side for every destination.
            int u=1;
            while(u<U && i*w+j*u+(l%2)*min(u,w)>joint[w][u])++u;
            int v=prev[u]+credit[w],d=w-t;
            require(v-G[which[p]][w]+Y[which[p]][w]<=d*rise[p],"local transfer");
            ++local;
            if(!d)continue;
            for(int a=0;a<3;++a){
                int delta=(d>0?a:-a);
                if(l+delta<0||l+delta>=2*(n-j)-1)continue;
                int q=p+delta;
                for(int b=0;b<=a;++b){
                    int mid=p+(d>0?b:-b), y=Y[which[mid]][w];
                    require(v-G[which[q]][w]+y-(toll[w]+(J/abs(d))*y)
                            <=min(d*rise[p],d*rise[q]),"reserve transfer");
                    ++extra;
                }
            }
        }
    }
    cout<<"t="<<t<<" J="<<J<<" leaves="<<m<<" triangles="<<triangles
        <<" local="<<local<<" with_middle="<<extra<<" verified\n";
    return 0;
} catch(const exception &e){cerr<<e.what()<<"\n";return 1;}
