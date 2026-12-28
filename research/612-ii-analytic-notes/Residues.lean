import ArcPrice
/-! The two dislocated end phases use the very same signed endpoint price. -/
namespace E612.Excursion
open Ledger HalfCore
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r p q x y : Int} {a u : HalfCore.Seq} {j k h n : Nat}

def T (a : HalfCore.Seq) (j n : Nat) :=
  26*(a j+a (j+n+1))+5*(D a j-D a (j+n))
def R (a : HalfCore.Seq) (j n : Nat) :=
  26*(a j+a (j+n+1))+10*(D a j-D a (j+n))

theorem phaseZero (s : Word r a u) (neg : G r a j (3*k)<0) :
    ∃ h, h<k ∧ 13*a (j+3*h+2)≤120*r+8 ∧
      13*(208*k+T a j (3*k))>26*(231*r-112) := by
  have e : ¬(∀ h, h<k → 120*r+8<13*a (j+3*h+2)) :=
    fun z => (Int.not_le_of_gt neg) (aligned s z)
  simp only [Classical.not_forall,Int.not_lt] at e
  obtain ⟨h,v,w⟩ := e
  have p := run s (j:=j) (k:=k) (h:=h) (by omega)
  have := s.triple (j+3*h)
  have := s.hu (j+3*h)
  unfold S at p
  unfold G at neg
  unfold T
  exact ⟨h,v,w,by omega⟩

theorem shiftOne (s : Word r a u) (j k : Nat) :
    18*r+u (j+1)-9≤8*k+E r a j (3*k+1)+a j+a (j+(3*k+1)+1) := by
  have m := mass s (j+3) k
  have t := s.triple j
  have v := join a (j+1) (3*k+1) 1
  simp only [total] at v
  rw [show j+1+(3*k+1)=j+(3*k+1)+1 by omega,show j+1+1+1=j+3 by omega] at v
  unfold E
  rw [total]
  rw [show ((3*k+1:Nat):Int)=3*(k:Int)+1 by omega]
  unfold phase at m
  grind

theorem phaseOne (s : Word r a u) (neg : G r a j (3*k+1)<0) :
    26*(18*r+u (j+1)-9)<208*k+T a j (3*k+1) := by
  have h := shiftOne s j k
  unfold T
  unfold G at neg
  omega

theorem counts (hr : 16≤r) (hp : 1≤p) (hq : 1≤q) (hx : 1≤x) (hy : 1≤y)
    (pair : q*x+p*y≤2*r*p*q) (big : 16*r≤x+y) : 10≤p+q := by
  by_cases d : p+q≤9
  · have w : x+y<2*r*max p q := by
      by_cases k : p≤q
      · rw [show max p q=q by omega]
        by_cases v : p<q
        · have := Int.mul_pos (show 0<q-p by omega) (show 0<x by omega)
          by_cases h : 2*r*q≤x+y
          · have := Int.mul_nonneg (show 0≤p by omega) (show 0≤x+y-2*r*q by omega)
            grind
          omega
        have e : p=q := by omega
        subst p
        have := Int.mul_pos (show 0<q by omega) (show 0<x+y-2*r*q by
          have := Int.mul_nonneg (show 0≤r by omega) (show 0≤4-q by omega)
          grind)
        grind
      rw [show max p q=p by omega]
      have := Int.mul_pos (show 0<p-q by omega) (show 0<y by omega)
      by_cases h : 2*r*p≤x+y
      · have := Int.mul_nonneg (show 0≤q by omega) (show 0≤x+y-2*r*p by omega)
        grind
      omega
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤8-max p q by omega)
    grind
  omega

theorem ends (s : Word r a u) (j h : Nat) :
    phase r a (j+3) h=E r a j (3*h+2)-9*r+a j-u (j+1)+9*(h+1:Int) ∧
    phase r a (j+4) h=E r a j (3*h+2)-9*r+a (j+(3*h+2)+1)-u (j+2)+9*(h+1:Int) := by
  have d := slide r a (j+3) h
  rw [show j+3+1=j+4 by omega,show j+3+3*h=j+(3*h+2)+1 by omega] at d
  have t := s.triple j
  have v := s.triple (j+1)
  rw [show j+1+1=j+2 by omega,show j+1+2=j+3 by omega] at v
  have e : phase r a (j+3) h=E r a j (3*h+2)-9*r+a j-u (j+1)+9*(h+1:Int) := by
    unfold phase E
    rw [total,total,show ((3*h+2:Nat):Int)=3*(h:Int)+2 by omega,
        show j+1+1+1=j+3 by omega]
    grind
  exact ⟨e,by omega⟩

theorem middle (s : Word r a u) (le : k≤h) :
    a (j+3+3*k) ≤ E r a j (3*h+2)+8*((h:Int)+1)+a j+a (j+(3*h+2)+1)-9*r-u (j+1)+1 := by
  have v := (ends s j h).2
  have d := slide r a (j+3) k
  rw [show j+3+1=j+4 by omega] at d
  have w := residual s (j+4) le
  have := mass s (j+3) k
  have := s.triple j
  have t := s.triple (j+1)
  rw [show j+1+1=j+2 by omega,show j+1+2=j+3 by omega] at t
  omega

theorem bill (s : Word r a u)
    (b : ∀ k, k≤h → a (j+3+3*k)≤11*r-9) :
    10*(h:Int)≤phase r a (j+3) h+phase r a (j+4) h := by
  induction h with
  | zero => simp [phase,total]
  | succ h ih =>
    have := ih (fun t g => b t (by omega))
    let i := j+3+3*h
    have z := b (h+1) (by omega)
    rw [show j+3+3*(h+1)=i+3 by unfold i; omega] at z
    have e := s.triple (i+1)
    have l := Ledger.pair s i
    have f := s.hu (i+1)
    rw [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] at e
    rw [show i+1+1=i+2 by omega] at f
    have q := counts s.hr (s.hu i) f (s.ha _) (s.ha _) l (by omega)
    rw [grow s,grow s,show j+4+3*h+1=i+2 by unfold i; omega]
    unfold i at *
    omega

theorem phaseTwo (s : Word r a u) (neg : G r a j (3*h+2)<0) :
    26*(20*r+u (j+1)-10)<208*((h:Int)+1)+T a j (3*h+2) ∨
    26*(18*r+u (j+1)+u (j+2)-10)<208*((h:Int)+1)+R a j (3*h+2) := by
  unfold G at neg
  unfold T R
  by_cases d : ∀ k, k≤h → a (j+3+3*k)≤11*r-9
  · have e := bill s d
    obtain ⟨v,w⟩ := ends s j h
    right
    omega
  simp only [Classical.not_forall,Int.not_le] at d
  obtain ⟨k,le,e⟩ := d
  have := middle s (j:=j) le
  left
  omega

end E612.Excursion
