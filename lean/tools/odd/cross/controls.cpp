// Floating point heuristics for propose.py only. Each proposal must be
// checked independently over the integers. Data pass via standard I/O.
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
struct P { double x,z; };
struct C {double a,b,c;double val(P y)const{return a*y.x+b*y.z+c;}};
int clip(P*f,P*g,int n,C a){
 int m=0; P x=f[n-1];double u=a.val(x);
 for(int i=0;i<n;++i){
  P y=f[i];double v=a.val(y);
  if(u*v<0)g[m++]={(x.x*v-y.x*u)/(v-u),(x.z*v-y.z*u)/(v-u)};
  if(v>=0)g[m++]=y;
  x=y;u=v;
 }
 return m;
}
int listctl(int t,int U,double R,int n,P *T,double*out){
 int k=0;
 for(int i=0;i<n;i++){
   P *a=T+3*i;
   double hi=max({a[0].x+a[0].z,a[1].x+a[1].z,a[2].x+a[2].z});
   double lo=min({a[0].x,a[1].x,a[2].x});
   for(int q=3*t/4;q<=U;q++){
    double den=hi+2*q-3*t;
    if(den+U*R<0)continue;
    int wmax=U;
    for(int p=1;p<=U;p++){
     if(den*p+U*U*R<lo*q-.00001)continue;
     int m0=wmax+1;
     for(int w=1;w<=wmax;w++){
       double L=max({0., p*(2./3*q-p),p*(2./3*q-w)+q*(w-q)})*R;
       double M=max({0., w*(2./3*q-w),w*(2./3*q-p)+q*(p-q)})*R;
       C c1={double(p-q),double(p),double(p*(2*q-3*t))+L+1e-4};
       C c2={double(w),double(w-q),double(w*(2*q-3*t))+M+1e-4};
       if(max({c1.val(a[0]),c1.val(a[1]),c1.val(a[2])})<1e-8||max({c2.val(a[0]),c2.val(a[1]),c2.val(a[2])})<1e-8)continue;
       int S=p+w;
       if (S==q&&2*q<=3*t)continue;
       C c3={double(S-q),double(S-q),double(S*(2*q-3*t))+R*max({0.,(q-S)*(p-q)-S*q/3.,(q-S)*(w-q)-S*q/3.})+1e-4};
       P b[10],d[12],e[12];int m=clip(a,b,3,c1);
       if(m<3)continue;
       int tmp=clip(b,e,m,c2);if(tmp<3)continue;int v=clip(e,d,tmp,c3);if(v<3)continue;
       double area=0;for(int u=0;u<v;u++)area+=(d[u].x-d[0].x)*(d[(u+1)%v].z-d[0].z)-(d[u].z-d[0].z)*(d[(u+1)%v].x-d[0].x);
       if(abs(area)<1e-13)continue;
       double *z=out+13*k++;
       z[0]=i;z[1]=p;z[2]=q;z[3]=w;z[4]=c1.a;z[5]=c1.b;z[6]=c1.c;z[7]=c2.a;z[8]=c2.b;z[9]=c2.c;z[10]=c3.a;z[11]=c3.b;z[12]=c3.c;
       wmax=w-1;break;
     }
     if(!wmax)break;
    }
   }
 }
 return k;
}
int reduce_rows(int t,int U,double R,int n,P*T,double*out,double fee){
 double vec[200000];
 if(U>60)return -1;
 int k=0;
 for(int i=0;i<n;++i){
  int m=listctl(t,U,R,1,T+3*i,vec);
  vector<C> rows;
  for(int j=0;j<m;++j){
   auto l=vec+13*j;
   double p=l[1],q=l[2],w=l[3];
   rows.push_back({q-w,p-q,p+q+w-3*t-max(q-t,0.)*fee-.005});
  }
  P f[4096],g[4096];f[0]={-2.,-2.};f[1]={2.,-2.};f[2]={2.,2.};f[3]={-2.,2.};int s=4;
  for(auto a:rows){
   int l=clip(f,g,s,a);
   if(l<3){s=0;break;}
   s=l;copy(g,g+l,f);
  }
  for(int j=0;j<m;++j){
   auto z=vec+j*13;
   bool keep=!s;
   for(int l=0;l<s;++l)if(rows[j].val(f[l])<.0001)keep=true;
   if(keep){
    z[0]=i;copy(z,z+13,out+k*13);k++;
   }
  }
 }
 return k;
}

int main(int argc, char **argv){
 if(argc!=4)return 1;
 int t=atoi(argv[1]), r=atoi(argv[2]), U=t==8?50:60;
 if((t!=8&&t!=9)||r<193)return 2;
 double fee=atof(argv[3]);
 static_assert(sizeof(P)==2*sizeof(double));
 P tri[3];
 // Each (p,q) emits at most one row, for its first w.
 vector<double> out(13*U*U);
 int i=0;
 while(cin.read(reinterpret_cast<char*>(tri),sizeof(tri))){
  int n=t==8?listctl(t,U,1/(r-1./3),1,tri,out.data()):
             reduce_rows(t,U,1/(r-1./3),1,tri,out.data(),fee);
  if(n<0||n>U*U)return 3;
  for(int j=0;j<n;++j)out[13*j]=i;
  cout.write(reinterpret_cast<char*>(out.data()),n*13*sizeof(double));
  ++i;
 }
 return cin.gcount()!=0||!cout;
}
