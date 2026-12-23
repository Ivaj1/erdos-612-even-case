// Computes the potential used in the lower bound proof and writes it to a file (6th argument).
// Lower bound: reduced states (b,c,t,x): last two layer sizes, clique number t of the last one, next layer e >= lo+x
// args r t m X threads [file].  cost 2*size - tt(2r^2-1); starts from potential 0; reports convergence (=no negative cycle)
fn main(){ let v:Vec<i64>=std::env::args().skip(1).take(5).filter(|x|x.parse::<i64>().is_ok()).map(|x|x.parse().unwrap()).collect(); let (r,tt,m,xm,nt)=(v[0],v[1],v[2],v[3],v[4] as usize);
 let k=2*r-1; let d=tt*(r-1)*(3*r+2); let p=tt*(2*r*r-1);
 let mu=(m+1) as usize; let ku=(k+1) as usize; let xu=(xm+1) as usize; let row=mu*ku*xu; // phi[b? first index][second][t][x]
 let lo=|b:i64,c:i64,t:i64|(d+(c+t-1)/t-b-c).max(1);
 let mut phi=vec![0i32;mu*row]; for b in 1..=m{for c in 1..=m{ let z=(2*(b+c)-2*p).min(0) as i32; let o=(b as usize*mu+c as usize)*ku*xu; for y in phi[o..o+ku*xu].iter_mut(){*y=z;} }} let mut dirty=vec![true;mu*mu*ku]; let w=std::time::Instant::now(); let mut it=0;
 loop{ it+=1; // target rows indexed by c
  let mut new=phi.clone(); let chunks:Vec<&mut [i32]>=new.chunks_mut(row).collect();
  let q=std::sync::Mutex::new(chunks.into_iter().enumerate().skip(1).collect::<Vec<_>>());
  let ch=std::sync::atomic::AtomicBool::new(false);
  std::thread::scope(|sc|{ for _ in 0..nt{ sc.spawn(||{ loop{ let item=q.lock().unwrap().pop(); let (cc,out)=match item{Some(x)=>x,None=>break}; let c=cc as i64;
     for b in 1..=m{ for t in 1..=k.min(c){ if !dirty[(b as usize*mu+cc)*ku+t as usize]{continue;} let l=lo(b,c,t); if l>m{continue;}
       let base=((b as usize)*mu+cc)*ku+t as usize; let src=&phi[base*xu..base*xu+xu]; let mut g=i32::MAX;
       for e in l..=m{ let x=(e-l) as usize; if x<xu{g=g.min(src[x]);} let nd=g as i64+2*e-p; if nd>=0{ if x>=xu{break;} continue;}
        for u in 1..=k.min(e){ // new constraint for (a=b,b=c,c=e,s=t,t=u)
          let tb=(e as usize*ku+u as usize)*xu; 
          if out[tb+xu-1] as i64<=nd && out[tb] as i64<=nd {  /* may still improve middle x */ }
          let mut em1=i64::MAX; for y in 0..=u.min(k-t){ let z=t+y; let need=z*d-t*b-(z-1)*(c+e); let f=if need<=0{1}else if y==0{i64::MAX}else{(need+y-1)/y}; if f<em1{em1=f;} if f==1{break;} }
          let mut em2=i64::MAX; for y in 0..=t.min(k-u){ let z=u+y; let need=z*d-y*b-(z-1)*(c+e); let f=if need<=0{1}else{(need+u-1)/u}; if f<em2{em2=f;} if f==1{break;} }
          let em=em1.max(em2); let l2=lo(c,e,u); let x2=((em-l2).max(0)).min(xm) as usize;
          if (nd as i32)<out[tb+x2]{out[tb+x2]=nd as i32; ch.store(true,std::sync::atomic::Ordering::Relaxed);} } } } } } }); } });
  // dirty
  for b in 1..mu{for c in 1..mu{for t in 1..ku{ let o=((b*mu+c)*ku+t)*xu; dirty[(b*mu+c)*ku+t]=new[o..o+xu]!=phi[o..o+xu]; }}}
  phi=new; let mn=*phi.iter().min().unwrap(); if it%5==0{println!("it {} min {} t {}s",it,mn,w.elapsed().as_secs());}
  if !ch.load(std::sync::atomic::Ordering::Relaxed){ println!("CONVERGED r={} t={} d={} bound mean>={}/2 minpot {} cap ok: {} its {} {}s",r,tt,d,p,mn,2*(m+1)-p>=(-(mn as i64)).max(2*p-4),it,w.elapsed().as_secs()); if let Some(f)=std::env::args().nth(6){ use std::io::Write; let mut o=std::io::BufWriter::new(std::fs::File::create(f).unwrap()); for h in [r,tt,m,xm]{o.write_all(&(h as i32).to_le_bytes()).unwrap();} for x in &phi{o.write_all(&x.to_le_bytes()).unwrap();} } return; }
  if (mn as i64) < -20*p {println!("diverging r={} t={} min {}",r,tt,mn);return;}
 }
}
