// Checks a potential file: for every admissible pair of consecutive windows, phi(next) <= phi(prev) + 2*size - p.
// This is exactly the hypothesis `Pot` of the Lean theorem `even_of_pot` (phi there is shifted by 2p-4).
// Conditions (S) and (P) are tested literally, without solving them for the next size. args: file threads
use std::sync::atomic::*;
fn main(){ let f=std::env::args().nth(1).unwrap(); let nt:usize=std::env::args().nth(2).unwrap().parse().unwrap();
 let raw=std::fs::read(f).unwrap(); let g=|i:usize|i32::from_le_bytes(raw[4*i..4*i+4].try_into().unwrap());
 let (r,t,m,xm)=(g(0) as i64,g(1) as i64,g(2) as i64,g(3) as i64); let k=2*r-1; let d=t*(r-1)*(3*r+2); let p=t*(2*r*r-1);
 let (mu,ku,xu)=((m+1) as usize,(k+1) as usize,(xm+1) as usize); assert!(raw.len()==4*(4+mu*mu*ku*xu));
 let phi=|b:i64,c:i64,v:i64,x:i64|g(4+((b as usize*mu+c as usize)*ku+v as usize)*xu+x as usize) as i64;
 // (S): v*d <= v*(b+e) + (v-1)*c
 let s_ok=|b:i64,c:i64,e:i64,v:i64| v*d<=v*(b+e)+(v-1)*c;
 // (P)
 let p_ok=|b:i64,c:i64,e:i64,h:i64,s:i64,v:i64|{ let mut a=false; for y in 0..=v.min(k-s){ if (s+y)*d<=s*b+(s+y-1)*(c+e)+y*h{a=true;break;} } if !a{return false;} for y in 0..=s.min(k-v){ if (y+v)*d<=y*b+(y+v-1)*(c+e)+v*h{return true;} } false};
 let next=AtomicI64::new(1); let bad=AtomicU64::new(0); let cnt=AtomicU64::new(0); let mn=AtomicI64::new(0);
 std::thread::scope(|sc|{ for _ in 0..nt{ sc.spawn(||{ loop{ let c=next.fetch_add(1,Ordering::Relaxed); if c>m{break;} let mut n=0u64; let mut lm=0i64;
   for b in 1..=m{ for s in 1..=k{ if s>c{ for x in 0..=xm{let q=phi(b,c,s,x); if q>(2*(b+c)-2*p).min(0)||q<4-2*p{bad.fetch_add(1,Ordering::Relaxed);}} continue; }
     let mut l=1; while l<=m && !s_ok(b,c,l,s){l+=1;}       // least size of the next layer allowed by (S)
     for x in 0..=xm{ let q=phi(b,c,s,x); lm=lm.min(q); if q>(2*(b+c)-2*p).min(0)||q<4-2*p{bad.fetch_add(1,Ordering::Relaxed);} }
     let mut gm=i64::MAX;
     for e in l..=m{ if e-l<=xm{gm=gm.min(phi(b,c,s,e-l));} let nd=gm+2*e-p; if nd>=0{continue;} // phi<=0 everywhere
       for v in 1..=k.min(e){ n+=1; if phi(c,e,v,xm)<=nd && phi(c,e,v,0)<=nd && (0..=xm).all(|x|phi(c,e,v,x)<=nd){continue;}
         let mut l2=1; while !s_ok(c,e,l2,v){l2+=1;} let mut x=0; while x<xm && !p_ok(b,c,e,l2+x,s,v){x+=1;}
         if phi(c,e,v,x)>nd{bad.fetch_add(1,Ordering::Relaxed);} } } } }
   cnt.fetch_add(n,Ordering::Relaxed); mn.fetch_min(lm,Ordering::Relaxed); } }); } });
 let mn=mn.load(Ordering::Relaxed); let bad=bad.load(Ordering::Relaxed);
 println!("r={} t={} d={} m={} transitions {} violations {} min {} (4-2p={}) cap {} => {}",r,t,d,m,cnt.load(Ordering::Relaxed),bad,mn,4-2*p,2*(m+1)-p>=2*p-4,if bad==0&&mn>=4-2*p&&2*(m+1)-p>=2*p-4{"VERIFIED"}else{"FAILED"});
}
