    // Additional instrumentation for the checked diagonal representation.
    // Called only during the read-only verification sweep.
    int64_t scans=0,live=0,padded=0,visits=0;
    int longest=0;
    string sample;
    void scan(int u,int q,int p,int w,int left,int right,int off,int i,int k){
        if(u<0)return;
        auto at=[&](int row,int column){
            assert(rows[row].first<=column && column<=rows[row].last);
            return *rows[row].at(column);
        };
        auto diff=[&](int row,int column){
            return at(row,column)-at(2*E-row,column+row-E);
        };
        ++visits;
        int cost=(p+q+w-27)*r+min(0,9-q);
        for(int j=left;j<=right;j+=1024) {
            int n=min(1024,right-j+1);
            ++scans;live+=n;padded+=n%2;
            int s=diff(i,j),t=diff(k,j+off);
            assert(abs(s)<=1048576 && abs(t)<=1048576);
            bool save=n>longest;
            ostringstream S,T;
            if(save){
                S<<s+1048576<<" ";T<<t+1048576<<" ";
            }
            int ms=s,mt=t;
            for(int v=0;v<n+n%2;v++) {
                int pos=j+min(n-1,v);
                int ns=diff(i,pos),nt=diff(k,pos+off);
                int ds=2048+ns-s,dt=2048+nt-t;
                assert(ds>=0 && ds<=4095 && dt>=0 && dt<=4095);
                ms+=ds;mt+=dt;
                assert(ms-2048*(v+1)==ns && mt-2048*(v+1)==nt);
                assert(mt-ms<=2*cost);
                if(save){
                    S<<hex<<setw(3)<<setfill('0')<<ds;
                    T<<hex<<setw(3)<<setfill('0')<<dt;
                }
                s=ns;t=nt;
            }
            if(save){
                longest=n;
                ostringstream f;
                f<<r<<" "<<u+j+off<<" "<<j<<" "<<j+off+w-q+u<<" "<<j+off
                 <<" "<<p<<" "<<q<<" "<<w<<" "<<n<<" "<<S.str()<<" "<<T.str();
                sample=f.str();
            }
        }
    }
