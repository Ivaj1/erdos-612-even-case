import BoxMid
namespace E612.Boxes
open HalfCore
set_option maxHeartbeats 3800000
set_option linter.unusedVariables false
variable {r d x y z p q w k m t l j u v a b c : Int} {n : Nat}

variable {i : Nat} {R S : Int} {f g F G : Vec}

theorem opposite (h : fork t x y z p q w l) (hp : 0<t+p) (hw : 0<t+w) :
    2≤t+q ∧ t+q+2≤(t+p)+(t+w) := by
  obtain ⟨a,b,d⟩ := h
  have e : l=2*(l/2)+1 := by omega
  have c : -l=2*(-l/2)+1 := by omega
  constructor
  · unfold caught at b
    rcases b with h|h|h|h <;> have := tightSlope e h <;> omega
  unfold against at d
  rcases d with h|h|h|h <;> have := tightSlope c h <;> omega

def cut (r t : Int) (f g : Vec) (i : Nat) (l : Int) :=
  fork t (shiftBal r f g i) (shiftBal r f g (i+1)) (shiftBal r f g (i+2))
    (g i) (g (i+1)) (g (i+2)) l

theorem countMid (a : cell R t f g i j) (b : cell S t f g i k)
    (hr : R+S=2*r) :
    (¬∃ m, cell r t f g i m) ↔ cut r t f g i (j+k) := by
  have e (h : Nat) : shiftBal R f g h+shiftBal S f g h=2*shiftBal r f g h := by
    have := congrArg (fun x=>x*g h) hr;unfold shiftBal;grind
  exact middle a b hr (e i) (e _) (e _)

theorem split (h : R+S=2*r) (t0 : 0<t) (o : R≤S)
    (a : fixed R t f g F) (b : fixed S t f g G) :
    (¬enabled r t f g) ↔ ∃ i, cut r t f g i (F i+G i) := by
  have c : RangeOK r t f g := by
    obtain ⟨k,l⟩ := a.1
    refine ⟨?_,l⟩
    intro i
    obtain ⟨e,v⟩ := k i
    have := Int.mul_nonneg (show 0≤r-R by omega) (show 0≤t by omega)
    grind
  constructor
  · intro u
    have v : ¬∀ i, ∃ j, cell r t f g i j := fun v => u ⟨c,v⟩
    obtain ⟨i,val⟩ := Classical.not_forall.mp v
    exact ⟨i,(countMid (a.2 i) (b.2 i) h).mp val⟩
  rintro ⟨i,val⟩ h'
  exact ((countMid (a.2 i) (b.2 i) h).mpr val) (h'.2 i)

theorem parity (h : R+S=2*r) (hr : 2≤r) (t0 : 1≤t) (o : R≤S)
    (s : Pattern n f g) (a : fixed R t f g F) (b : fixed S t f g G)
    (ev : ∀ i, (F i+G i)%2=0) : Large.Counter r t := by
  apply (criterion hr t0).mpr
  refine ⟨n,f,g,s,?_⟩
  apply Classical.byContradiction
  intro u
  obtain ⟨i,p⟩ := (split h t0 o a b).mp u
  have j := ev i;have z := p.1; omega

theorem choice (h : enabled r t f g) : ∃ F, fixed r t f g F :=
  ⟨fun i => Classical.choose (h.2 i),h.1,fun i => Classical.choose_spec (h.2 i)⟩
end E612.Boxes
