import JettyTrade
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

theorem high (hr : 16≤r) (s : Core r n a b t) (l : j+1<n) (h1 : 14≤t j) (h2 : 14≤t (j+1)) :
    a (j+1)<a j ∧ b (j+1)≤b (j+2) ∧ a (j+1)+b (j+1)≤a j+b j ∧
    a (j+1)+t j-a j≤7 ∧
    (b (j+1)=1 ∨ b (j+1)+t (j+1)-b (j+2)≤14) ∧
    (15≤t (j+1) → b (j+1)=1 ∨ b (j+1)+t (j+1)-b (j+2)≤13) ∧
    (t j≤t (j+1) → b (j+1)-b j ≤ b (j+2)-b (j+1)) ∧
    (t (j+1)≤t j → a (j+1)-a (j+2) ≤ a j-a (j+1)) := by
  have w:=strict hr s (by omega : j+1≤n)
  obtain ⟨y,z⟩:=mono s.line s.bottom l h1 h2 w
  obtain ⟨g1,g2,g3⟩:=fast s.line s.bottom l h1 h2 w
  exact ⟨y,z,slope s.line s.bottom l h1 h2 w,g1,g2,g3,curve s.line s.bottom l h1 h2 w⟩

theorem crossed (hr : 16≤r) (s : Core r n a b t) :
    ∃ y z R p q w N, 7≤q ∧ q<118 ∧
      problem r (a 0) (b 0) (b n) (a n) y z R p q w (mass a b t n) N := by
  obtain ⟨y,z,R,p,q,w,e,v,z1,c,f⟩:=s.best.exitStep
  obtain ⟨N,j⟩:=pack s.line
  have b0:=s.line.on 0 (by omega)
  exact ⟨y,z,R,p,q,w,N,(Hill.low v.toStep).1,e,restriction hr b0.1 b0.2.2 j v z1 c f⟩

theorem equivalent (hr : 16≤r) :
    allSafe r ↔ ¬∃ n a b t, Core r n a b t := by
  rw [criterion hr]
  constructor
  · rintro no ⟨n,a,b,t,s⟩
    exact no ⟨_,_,_,_,_,s.best.toOff⟩
  exact fun no m => no (obtainCore m)

open HalfCore
theorem witness (hr : 16≤r) (pos : 0<n) (pa : per n a) {u : Series} (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) :
    ∃ k x y t, Core r k x y t ∧
      (∃ Z C R p q w N, 7≤q ∧ q<118 ∧ problem r (x 0) (y 0) (y k) (x k) Z C R p q w (mass x y t k) N) ∧
      (∀ i, i<k → 7≤t i ∧ t i<118) ∧
      (∀ i j, i<j → j≤k → (x i≠x j ∨ y i≠y j) ∧ ruleOn x y t i j) := by
  have g : ∃ k x y t, Core r k x y t := by
    apply Classical.byContradiction
    intro h
    have := nine hr pos pa pu ha hu tr cc ((equivalent hr).mpr h)
    omega
  obtain ⟨k,x,y,t,s⟩:=g
  exact ⟨k,x,y,t,s,crossed hr s,fun i l=>⟨(Hill.low (s.line.go i l).toStep).1,s.cap i l⟩,
    fun i j m h => ⟨loopless s m h,trade hr s (by omega) h⟩⟩
end E612.Jetty
