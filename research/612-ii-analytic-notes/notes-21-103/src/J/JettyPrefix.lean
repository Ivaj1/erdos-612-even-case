import JettyOpt
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

theorem strict (hr : 16≤r) (w : Core r n a b t) (h : k≤n) : b k<a k := by
  have s:=loss w
  induction k with
  | zero =>
    by_cases e : a 0≤b 0
    · have := Bank.easy hr e
      have z := shortfall s h
      have : mass a b t 0=0 := by unfold mass;rw [HalfCore.total];omega
      omega
    omega
  | succ k ih =>
    have l := ih (by omega)
    have u := s.line.go k (by omega)
    have b0 := (s.line.on (k+1) h).2.1
    by_cases e : a (k+1)=b (k+1)
    · have z := shortfall s h
      rw [extra] at z
      have :=speed u
      have g:=w.best.opt (a 0) (b 0) (a k) (b k) (mass a b t k)
        ⟨w.best.pos,w.best.inside,pack (trim s.line (by omega)),⟨_,_,_,_,_,_,w.cap k (by omega),u,
          by omega,by omega,by unfold Bank.share;omega⟩⟩
      have :=Shore.past s.line (by omega : k≤n)
      unfold cost at g;omega
    omega

theorem suffix (w : Core r n a b t) (l : 0<k) (u : k≤n) :
    2*mass a b t k+tag r (a k) (b k)<tag r (a 0) (b 0) := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le u
  by_cases z : tag r (a 0) (b 0)≤2*mass a b t k+tag r (a k) (b k)
  · obtain ⟨y,z1,R,p,q,s,b0,v,h,c,f⟩:=w.best.exitStep
    have m:=slideMass a b t k n
    obtain ⟨x,_,y1⟩:=w.line.on k u
    have g:=w.best.opt (a k) (b k) (a (k+n)) (b (k+n))
       (mass (slide a k) (slide b k) (slide t k) n)
       ⟨x,y1,pack (slideTrail w.line),⟨y,z1,R,p,q,s,b0,v,h,c,by unfold Bank.share at *;omega⟩⟩
    have := costLine (trim w.line u)
    unfold cost at *;omega
  omega

theorem bills (hr : 16≤r) (w : Core r n a b t) :
    1≤n ∧ 4*(n:Int)<a 0-b 0+7 ∧ 8*(n:Int)<27*r+2 ∧
    ∀ k, k≤n → b k<a k ∧
      2*mass a b t k-tag r (a 0) (b 0)+4*((n:Int)-k)<a k-b k ∧
      (0<k → 2*mass a b t k+tag r (a k) (b k)<tag r (a 0) (b 0)) := by
  have s:=loss w
  have u:=Shore.length hr s
  refine ⟨?_,u.1,u.2,fun k h => ⟨strict hr w h,shortfall s h,fun hp => suffix w hp h⟩⟩
  by_cases h : n=0
  · subst n
    have sb:=s.bad
    rw [show mass a b t 0=0 by unfold mass;rw [HalfCore.total];omega] at sb
    exact False.elim (start hr (s.line.on 0 (by omega)).2.2 sb)
  omega
end E612.Jetty
