// Expand only the heights of the existing joint8/joint9 triangular charts.
// The certificate checker never reads these files.
#include "check.hpp"
#include <array>
#include <string>
using namespace std;
using catalog::require;
int main() try {
    ios::sync_with_stdio(false);
    int root,n,den,m,t,b,c;
    require(bool(cin>>root>>n>>den>>m>>t>>b>>c) && n==2848 && root==178 &&
            den==65536 && (t==8 || t==9) && m>=1 && m<=n*n,"header");
    vector<int> p((n+1)*(n+1),-1);
    auto at=[&](int i,int j)->int&{return p.at(i*(n+1)+j);};
    for(int l=0;l<m;l++) {
        array<int,3> a,v,q={0,1,2};
        int s;
        for(int &z:a)require(bool(cin>>z)&&z>=0&&z<n,"address");
        require(bool(cin>>s)&&(s==0||s==1),"orientation");
        for(int &z:v)require(bool(cin>>z)&&z>-8388608&&z<8388608,"height");
        int row=a[0]+a[1]+a[2]+1+s;
        require(n%row==0 && row%root==0,"size");
        int h=n/row;
        do {
            int sign=q[1]==(q[0]+1)%3 ? 1 : -1;
            for(int x=0;x<=h;x++)for(int y=0;y<=h;y++){
                int z=(1+s)*h-x-y;
                if(z<0||z>h)continue;
                int w=(s?h-x:x)*v[q[0]]+(s?h-y:y)*v[q[1]]+(s?h-z:z)*v[q[2]];
                require(w%h==0,"fractional vertex");
                int k=8388608+sign*(w/h);
                int &u=at(h*a[q[0]]+x,h*a[q[1]]+y);
                require(u==-1||u==k,"inconsistent vertex");
                u=k;
            }
        }while(next_permutation(q.begin(),q.end()));
    }
    cout<<t<<" "<<n<<" 36 0 "<<den<<" 33423\n";
    for(int i=0;i<n;i++){
        for(int j=0;j<n;j++){
            int k=i+j<=n?at(i,j):at(n-j,n-i);
            require(k>=0,"hole");
            cout<<k<<" ";
        }
        cout<<"\n";
    }
    return 0;
} catch(const exception&e){cerr<<e.what()<<"\n";return 1;}
