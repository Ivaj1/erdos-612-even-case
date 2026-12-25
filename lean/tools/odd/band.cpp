// Joint certificates for LOWER <= r <= UPPER. Rows are source debts followed
// by upper bounds on the incoming debt at a given new excess.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char** argv){
  assert(argc==4);
  const int a=LOWER,b=UPPER;
  int S=stoi(argv[1]), t=stoi(argv[2]), U=stoi(argv[3]);
  int base=3*t*S, N=base+2*(U-t)+1, k=2*S;
  vector<unsigned char> debt(N*N*(U+1));
  vector<bool> queued(N*N);
  vector<int> todo;
  auto row=[&](int j){return &debt[j*(U+1)];};
  auto raise=[&](int x,int y,int w,int amount){
    int j=x+N*y;
    auto a=row(j);
    if(amount<=a[w])return;
    if(amount>U+1-t){cerr<<"over budget\n";exit(1);}
    if(!queued[j]){queued[j]=true;todo.push_back(j);}
    for(;w>=1&&amount>a[w];--w)a[w]=amount;
  };
  auto incoming=[&](int x,int y,int w){
    if(x==0||y==0||y>k*w)return 0;
    int A=k*w-y;
    int u=A==0 ? x*w+1 : min((x-1)*w/A+1,x*w/(A+1)+1);
    return u>U ? 0 : int(row(x+N*y)[u]);
  };
  // A predecessor with excess beyond the stored cap has debt zero.
  for(int x=1;x<=k*(t-1);++x)for(int y=1;x+y<base;++y)
    for(int w=(x+k-1)/k;w<t;w++)raise(x,y,w,t-w);
  int steps=0;while(!todo.empty()){if(++steps>900)return 3;
    vector<int> batch;
    batch.swap(todo);
    for(int j:batch){
      int x=j%N,y=j/N;
      queued[j]=false;
      for(int w=(y+k-1)/k;w<=min(U,t+row(j)[1]-1);++w){
        int v=incoming(x,y,w)+t-w;
        if(v<=0)continue;
        int z=base-x-y;
        int h=(w-t)*S;
        int l=h>=0?h/b:-((-h+a-1)/a),u=h>=0?(h+a-1)/a:-((-h)/b);
        for(int j=max(1,z+l);j<=z+u;j++)raise(y,j,w,v);
      }
    }
  }
  cout<<"noncomputable def table"<<S<<"_"<<t<<" : Table := dilateCertificate% "
      <<N-1-U<<" "<<k<<" "<<2*t<<" "<<U<<" \"\n";
  auto enc=[](int v){assert(v>=0&&v<64);return char(v+48+(v>=44));};
  for(int i:{0,1})for(int w=1;w<=U;++w){
    int last=0,len=0;
    auto flush=[&](){if(len)cout<<enc(last)<<enc(len-1);len=0;};
    for(int j=0;j<N*N;j++){
      int h=i?incoming(j%N,j/N,w):row(j)[w];
      if(len==64||h!=last)flush();
      last=h;len++;
    }
    flush();
    cout<<"\n";
  }
  cout<<"\"\n";
}
