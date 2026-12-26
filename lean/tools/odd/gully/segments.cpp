// Reuse the v22 exact slot projection, replacing the midpoint measurements.
// Each source and destination use the same lattice as the proof.
// Count certificates. These numbers play no role in the Lean verdict.
        struct Point {int x,src,dst;};
        bool any=false;
        int best=-1000000000,bx=0,bz=0;
        auto tight=[&](int x,int z){
            int den=x+z+K;
            return m<=F || ((z+p==q+1 || (p-1)*den<q*x) &&
                            (x+w==q+1 || (w-1)*den<q*z));
        };
        for(int z=zs.lo;z<=zs.hi;++z)for(int x=span[z].lo;x<=span[z].hi;++x) {
            int den=x+z+K;
            assert(0<den && L<=den && den<=D && q*x<=p*den && q*z<=w*den);
            assert(x+w>q && z+p>q && xs.contains(x));
            ++slots;
            int v=step(x,z);
            if(v>best||(v==best&&(bx<x||(bx==x&&bz<z)))){
                best=v;bx=x;bz=z;any=true;
            }
        }
        if(!any)continue;
        assert(best<=budget);
        ++active;
        if(tight(bx,bz))++anchors;
        for(int z=zs.lo;z<=zs.hi;++z){
            Point left[2];
            // Compare two ranges after subtracting the same linear function.
            // The rows of tight x must be contiguous for this measurement.
            int slope[]={-43*a/100,-a/4,-a/8,-a/16,-a/32,-a/64,-1,0,1,a/64,
                         a/32,a/16,a/8,a/4,a/2,85*a/100};
            int lower[2][16]={},upper[2][16]={};
            int previous=-1;

            bool have[2]={false,false};
            int sign=0,prev=0;
            for(int x=span[z].lo;x<=span[z].hi;++x){
                if(!tight(x,z))continue;
                Point now{x,price(x,z+p-q),price(x+w-q,z)};
                int val=now.dst-now.src;
                if(previous>=0)assert(previous+1==x);
                for(int j=0;j<2;j++){
                    int lim=j?best:budget;
                    bool ok=false;
                    if(previous>=0){
                        for(int k=0;k<16;++k){
                            lower[j][k]=min(lower[j][k],now.src-x*slope[k]);
                            upper[j][k]=max(upper[j][k],now.dst-x*slope[k]);
                            ok|=upper[j][k]-lower[j][k]<=lim;
                        }
                    }
                    if(!ok){
                        ++tilted[j];
                        for(int k=0;k<16;++k){
                            lower[j][k]=now.src-x*slope[k];upper[j][k]=now.dst-x*slope[k];
                        }
                    }
                }
                previous=x;
                if(!have[0]){++runs;++nonempty;}
                else if(val!=prev){
                    int d=(val>prev)?1:-1;
                    if(sign && sign!=d)++runs;
                    sign=d;
                }
                prev=val;
                ++fronts;
                for(int j=0;j<2;++j){
                    int lim=j?best:budget;
                    if(have[j]){
                        auto L=left[j];
                        int n=x-L.x;
                        int ub=min(100*(L.dst-now.src)+85*a*n,
                                   100*(now.dst-L.src)+43*a*n);
                        if(ub<=100*lim)continue;
                    }
                    left[j]=now;have[j]=true;++segments[j];
                }
            }
        }
    }
    cout<<a<<","<<b<<","<<active<<","<<slots<<","<<fronts<<","<<nonempty<<","<<anchors
        <<","<<segments[0]<<","<<segments[1]<<","<<runs<<","<<tilted[0]<<","<<tilted[1]<<"\n";
}
