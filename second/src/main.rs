// Second, separately written lower-bound computation for part (B) (by the referee agent; shares no code with ../lower and ../verify).
// usage: second r t m threads [max sweeps]
// Exact min total weight sum(2 n_i - p) over finite sequences n_j..n_l in [1,m] with clique numbers s_i in [1,min(k,n_i)]
// satisfying every (S) and (P) inequality whose window lies inside the sequence.
// State (c,e,v,F): last two sizes c=n_{i-1}, e=n_i, v=s_i, F=least admissible n_{i+1} (from (S) at i and (P) at i-1), F in 1..=m+1.
// Thresholds derived here by hand (ceil divisions), cross-checked against a literal test on random inputs.
use std::sync::atomic::{AtomicI32,AtomicBool,AtomicUsize,Ordering::Relaxed};
fn cdiv(a:i64,b:i64)->i64{ // ceil(a/b), b>0
    let q=a.div_euclid(b); if a.rem_euclid(b)==0{q}else{q+1} }
fn main(){
  let a:Vec<i64>=std::env::args().skip(1).map(|x|x.parse().unwrap()).collect();
  let (r,t,m,nt)=(a[0],a[1],a[2],a[3] as usize); let maxit=if a.len()>4{a[4]}else{100000};
  let k=2*r-1; let d=t*(r-1)*(3*r+2); let p=t*(2*r*r-1);
  let lo=|b:i64,c:i64,s:i64|->i64{ (d-b-c+cdiv(c,s)).max(1) };            // (S) at layer c: s d <= s(b+e)+(s-1)c
  // (P) threshold on n_{i+2}=g, given n_{i-1}=c, n_i+n_{i+1}=sg, s_i=v, s_{i+1}=w
  let inf=i64::MAX/4;
  let pth=|c:i64,sg:i64,v:i64,w:i64|->i64{
     let mut t1=inf; for y in 0..=w.min(k-v){ let need=(v+y)*d-v*c-(v+y-1)*sg; let th=if y==0{ if need<=0{-inf}else{inf} }else{cdiv(need,y)}; t1=t1.min(th);}
     let mut t2=inf; for y in 0..=v.min(k-w){ let need=(y+w)*d-y*c-(y+w-1)*sg; let th=cdiv(need,w); t2=t2.min(th);}
     t1.max(t2)};
  // literal tests
  let s_lit=|b:i64,c:i64,e:i64,s:i64| s*d<=s*(b+e)+(s-1)*c;
  let p_lit=|b:i64,c:i64,e:i64,f:i64,s:i64,v:i64|{
     (0..=k).any(|y| y<=v && s+y<=k && (s+y)*d<=s*b+(s+y-1)*(c+e)+y*f) &&
     (0..=k).any(|y| y<=s && y+v<=k && (y+v)*d<=y*b+(y+v-1)*(c+e)+v*f)};
  let mut seed=12345u64; let mut rnd=|n:i64|{seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;(seed%(n as u64)) as i64};
  for _ in 0..200000{ let (b,c,e)=(1+rnd(m),1+rnd(m),1+rnd(m)); let s=1+rnd(k.min(c)); let v=1+rnd(k.min(e)); let f=rnd(2*m+3)-m;
     let l=lo(b,c,s);
     if f>=1 { assert_eq!(s_lit(b,c,f,s), f>=l); }
     assert_eq!(p_lit(b,c,e,f,s,v), f>=pth(b,c+e,s,v), "P {} {} {} {} {} {}",b,c,e,f,s,v); }
  let (mu,ku)=((m+1) as usize,(k+1) as usize); let fu=mu+1; // F in 0..=m+1
  let idx=|c:usize,e:usize,v:usize,f:usize| ((c*mu+e)*ku+v)*fu+f;
  let big=1_000_000_000i32;
  let vv:Vec<AtomicI32>=(0..mu*mu*ku*fu).map(|_|AtomicI32::new(big)).collect();
  for b in 1..=m{for c in 1..=m{for s in 1..=k.min(c){ let f0=lo(b,c,s).min(m+1) as usize; vv[idx(b as usize,c as usize,s as usize,f0)].store((2*(b+c)-2*p) as i32,Relaxed);}}}
  // PT table [c][sg][v][w]
  let su=(2*m+1) as usize; let mut pt=vec![0i64;mu*su*ku*ku];
  for c in 1..=m{for sg in 2..=2*m{for v in 1..=k{for w in 1..=k{ pt[((c as usize*su+sg as usize)*ku+v as usize)*ku+w as usize]=pth(c,sg,v,w);}}}}
  let t0=std::time::Instant::now(); let mut it=0; let floor=-(200*p) as i32;
  loop{ it+=1; let ch=AtomicBool::new(false); let next=AtomicUsize::new(1); let dive=AtomicBool::new(false);
    std::thread::scope(|sc|{ for _ in 0..nt{ sc.spawn(||{ let mut w=vec![big;mu+1]; loop{ let c=next.fetch_add(1,Relaxed); if c>m as usize{break;}
      for e in 1..=m as usize{ for v in 1..=(k as usize).min(e){
        // prefix min over F<=f
        let mut cur=big; let mut any=false; for f in 0..=mu{ let x=vv[idx(c,e,v,f)].load(Relaxed); if x<cur{cur=x;} w[f]=cur; if cur<big{any=true;} }
        if !any{continue;}
        for f in 1..=m as usize{ if w[f]>=big{continue;} let val=w[f]+(2*f as i32)-(p as i32); if val<floor{dive.store(true,Relaxed);}
          for v2 in 1..=(k as usize).min(f){
            let l2=lo(e as i64,f as i64,v2 as i64); let pp=pt[((c*su+e+f)*ku+v)*ku+v2];
            let ff=l2.max(pp).max(1).min(m+1) as usize;
            let o=vv[idx(e,f,v2,ff)].fetch_min(val,Relaxed); if val<o{ch.store(true,Relaxed);} } } } } } }); } });
    let mn=vv.iter().map(|x|x.load(Relaxed)).min().unwrap();
    if it%10==0{eprintln!("it {} min {} {:.1}s",it,mn,t0.elapsed().as_secs_f64());}
    if dive.load(Relaxed){ println!("r={} t={} d={} p={} m={}: DIVERGES (negative cycle within cap) after {} sweeps, min {} ; {:.1}s",r,t,d,p,m,it,mn,t0.elapsed().as_secs_f64()); return; }
    if !ch.load(Relaxed) { 
      let cap_ok=2*(m+1)-p>=2*p-4;
      println!("r={} t={} d={} p={} m={}: converged after {} sweeps, exact min segment weight {} (4-2p={}), cap ok {} => {} ; {:.1}s",r,t,d,p,m,it,mn,4-2*p,cap_ok, if (mn as i64)>=4-2*p && cap_ok{"BOUND D<=2n/p+1 HOLDS"}else{"FAILS"},t0.elapsed().as_secs_f64());
      // witness of the minimum states other than trivial
      return; }
    if it as i64>=maxit{ println!("stopped at {} sweeps, min {}",it,mn); return;}
  }
}
