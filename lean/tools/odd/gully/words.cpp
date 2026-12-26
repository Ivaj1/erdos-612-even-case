// Clip each row analytically to its tight part. No search for a maximizer.
// In read mode the producer's greedy decisions are not repeated.
        auto active=[&](int x,int z){
            if(!span[z].contains(x))return false;
            int t=x+z+K;
            return m<=F || ((z+p==q+1 || (p-1)*t<q*x) &&
                            (x+w==q+1 || (w-1)*t<q*z));
        };
        const int slope[]={0,-43*a/100,-a/4,-a/8,-a/16,-a/32,-a/64,-1,1,
                           a/64,a/32,a/16,a/8,a/4,a/2,85*a/100};
        for(int z=zs.lo;z<=zs.hi;++z){
            int l=span[z].lo,h=span[z].hi,H=z+K;
            if(l>h)continue;
            if(m>F){
                int t=p-1;
                if(z+p!=q+1){
                    if(q>t)l=max(l,ceildiv(t*H+1,q-t));
                    if(q==t && t*H>=0)continue;
                    if(q<t){
                        if(t*H>=0)continue;
                        h=min(h,(-t*H-1)/(t-q));
                    }
                }
                if(w>1)h=min(h,max(q+1-w,(q*z-1)/(w-1)-H));
            }
            if(l>h)continue;
            assert(active(l,z)&&active(h,z)&&!active(l-1,z)&&!active(h+1,z));
            auto src=[&](int x){return price(x,z+p-q);};
            auto dst=[&](int x){return price(x+w-q,z);};
            ++nr;cells+=h+1-l;
            if(reading){
                for(int x=l;x<=h;){
                    int n=0,shift=0,last;
                    do{
                        last=cin.get();
                        if(last<0||shift>14)return 3;
                        n+=(last&127)<<shift;shift+=7;
                    }while(last&128);
                    if(shift>7 && !last)return 4;
                    int hi=x+n/16,c=slope[n%16];
                    if(hi>h)return 5;
                    int top=-1000000000,bot=1000000000;
                    [[maybe_unused]] const int start=x;
                    for(;x<=hi;++x){
                        top=max(top,dst(x)-c*x);
                        bot=min(bot,src(x)-c*x);
                    }
                    if(top-bot>budget)return 6;
#ifdef MEASURE_REUSE
                    stats.check(src,dst,start,hi,z,p,q,w,c,n%16,top,bot);
#endif
                    ++nw;
                }
            }else{
                auto send=[&](int v){
                    while(v>=128){cout.put(char(128+(v&127)));v>>=7;}
                    cout.put(char(v));++nw;
                };
                int lower[16],upper[16],id=0,left=l;
                for(int x=l;x<=h;++x){
                    int s=src(x),d=dst(x);
                    if(d-s>budget)return 7;
                    int found=-1;
                    if(x>l){
                        for(int k=0;k<16;++k){
                            lower[k]=min(lower[k],s-x*slope[k]);
                            upper[k]=max(upper[k],d-x*slope[k]);
                            if(found<0 && upper[k]-lower[k]<=budget)found=k;
                        }
                    }
                    if(found>=0){id=found;continue;}
                    if(x>l)send(16*(x-1-left)+id);
                    left=x;id=0;
                    for(int k=0;k<16;++k){
                        lower[k]=s-x*slope[k];upper[k]=d-x*slope[k];
                    }
                }
                send(16*(h-left)+id);
            }
        }
    }
    if(reading && cin.peek()!=EOF)return 8;
    cerr<<a<<","<<b<<","<<nr<<","<<cells<<","<<nw<<"\n";
#ifdef MEASURE_REUSE
    if(reading)stats.report(a,b,nw,cells);
#endif
    return cout?0:9;
}
