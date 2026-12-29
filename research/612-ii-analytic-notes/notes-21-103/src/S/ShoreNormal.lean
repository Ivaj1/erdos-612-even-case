import ShoreSuffix
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

open Reef
structure Normal (r : Int) (n : Nat) (a b t : Series) : Prop where
  line : Trail r n a b t
  bad : fails r (a 0) (b 0) (a n) (b n) (mass a b t n)
  first : minimal r n
  low : smallest r n t
  bottom : least r n t a b
  length : 1≤n ∧ 4*(n:Int)<a 0-b 0+7 ∧ 8*(n:Int)<27*r+2
  bills : ∀ k, k≤n → b k<a k ∧
    2*mass a b t k-tag r (a 0) (b 0)+4*((n:Int)-k)<a k-b k ∧
    (0<k → 2*mass a b t k+tag r (a k) (b k)<tag r (a 0) (b 0))
  each : ∀ j, j<n → ∀ q, pivot r q (a j) (b j) (a (j+1)) (b (j+1)) → t j≤q
  high : ∀ j, j+1<n → 14≤t j → 14≤t (j+1) →
    a (j+1)<a j ∧ b (j+1)≤b (j+2) ∧ a (j+1)+b (j+1)≤a j+b j ∧
    a (j+1)+t j-a j≤7 ∧
    (b (j+1)=1 ∨ b (j+1)+t (j+1)-b (j+2)≤14) ∧
    (15≤t (j+1) → b (j+1)=1 ∨ b (j+1)+t (j+1)-b (j+2)≤13) ∧
    (t j≤t (j+1) → b (j+1)-b j ≤ b (j+2)-b (j+1)) ∧
    (t (j+1)≤t j → a (j+1)-a (j+2) ≤ a j-a (j+1))

theorem reduce (hr : 16≤r) (s : Loss r n a b t) :
    ∃ k u v f, Normal r k u v f := by
  obtain ⟨k,c,d,q,h,m⟩:=choose s
  obtain ⟨u,v,t0,h0,l⟩:=byQ h
  obtain ⟨A,B,g,b0⟩:=Shore.bottom h0.line
  have f:=preserve g h0
  obtain ⟨n1,n2,n3,e⟩:=boundsOn hr f m
  refine ⟨k,A,B,t0,⟨f.line,f.bad,m,l,b0,⟨n1,n2,n3⟩,e,fun _ i _ p=> Shore.each f l i p,?_⟩⟩
  intro j i h1 h2
  have w:=(e (j+1) (by omega)).1
  obtain ⟨y,z⟩:=mono f.line b0 i h1 h2 w
  obtain ⟨g1,g2,g3⟩:=fast f.line b0 i h1 h2 w
  exact ⟨y,z,slope f.line b0 i h1 h2 w,g1,g2,g3,curve f.line b0 i h1 h2 w⟩

theorem crossed (hr : 16≤r) (s : Normal r n a b t) :
    ∃ y z R p q w N, problem r (a 0) (b 0) (b n) (a n) y z R p q w (mass a b t n) N := by
  obtain ⟨y,z,R,p,q,w,v,e,c,f⟩:=s.bad
  obtain ⟨N,j⟩:=pack s.line
  have b0:=s.line.on 0 (by omega)
  exact ⟨y,z,R,p,q,w,N,restriction hr b0.1 b0.2.2 j v e c f⟩

theorem equivalent (hr : 16≤r) :
    allSafe r ↔ ¬∃ n a b t, Normal r n a b t := by
  constructor
  · rintro ok ⟨n,a,b,t,s⟩
    obtain ⟨y,z,R,p,q,w,v,e,c,f⟩:=s.bad
    obtain ⟨N,j⟩:=pack s.line
    obtain ⟨hb,ha,m⟩:=s.line.on 0 (by omega)
    exact f (ok _ _ (by omega) hb m _ _ _ _ _ _ _ _ _ _ j v e c)
  intro no A B ha hb e L x y z R p q w M N j v g c
  apply Classical.byContradiction
  intro f
  obtain ⟨n,a,b,t,d,ia,ib,ix,il,im⟩:=unpack j hb e
  apply no
  apply reduce hr (n:=n) (a:=a) (b:=b) (t:=t)
  refine ⟨d,?_⟩
  rw [ia,ib,ix,il,im]
  exact ⟨y,z,R,p,q,w,v,g,c,f⟩

open HalfCore
theorem witness (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) :
    ∃ k x y t, Normal r k x y t ∧
      ∃ Z C R p q w N, problem r (x 0) (y 0) (y k) (x k) Z C R p q w (mass x y t k) N := by
  have g : ∃ k x y t, Normal r k x y t := by
    apply Classical.byContradiction
    intro h
    have := Bank.nine hr pos pa pu ha hu tr cc ((equivalent hr).mpr h)
    omega
  obtain ⟨k,x,y,t,s⟩:=g
  exact ⟨k,x,y,t,s,crossed hr s⟩
end E612.Shore
