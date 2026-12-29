import ChordExpr
namespace E612.Chords
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}
variable {e : Args} {K : Int} {L U : Aff}

def Valid (e : Args) (A : List Expr) := ∀ u ∈ A, 0≤atE e u

theorem implies (v : Region e l K L U) {A : List Expr} (h : A.all (good l K L U)=true) : Valid e A := by
  intro u f;exact positive v ((List.all_eq_true.mp h) u f)

theorem cons {A : List Expr} {x : Expr} :
    Valid e (x::A) ↔ 0≤atE e x ∧ Valid e A := by simp [Valid]
theorem cat {A B : List Expr} : Valid e (A++B) ↔ Valid e A ∧ Valid e B := by
  simp [Valid]
  grind
theorem empty : Valid e [] := by simp [Valid]

def degree (t : Aff) := times t (times (con 3) R-lit 1)
def enough (t p q w : Aff) (x b : Expr) :=
  let d := degree t
  let y := d+cast p-x-b
  let z := b+cast q-cast p
  [x-lit 1,times p R-x,times (con 2) d-x,z-lit 1,times w R-z,times (con 2) d-z,
    y-lit 1,times (con 2) d-y,
    times q (times p (times (con 2) R))-times q (x+cast p-lit 1)-times p y,
    times q (times w (times (con 2) R))-times q (z+cast w-lit 1)-times w y]

theorem atDegree (t : Aff) : atE e (degree t)=atS e.s t*(3*e.r-1) := by
  simp only [degree,eTimes,eSub,eR,eLit,affConst]

theorem sound {t p q w : Aff} {x b : Expr} (v : Valid e (enough t p q w x b)) :
    Lane.tests e.r (atS e.s t) (atS e.s p) (atS e.s q) (atS e.s w) (atE e x) (atE e b) := by
  simp only [enough,cons,empty,and_true,eSub,eAdd,eTimes,eCast,eR,eLit,affConst,atDegree] at v
  unfold Lane.tests;dsimp only
  have i : atS e.s q*(atS e.s p*(2*e.r))=2*e.r*atS e.s p*atS e.s q := by grind
  have j : atS e.s q*(atS e.s w*(2*e.r))=2*e.r*atS e.s w*atS e.s q := by grind
  have := Int.mul_comm e.r (atS e.s p);have := Int.mul_comm e.r (atS e.s w)
  omega

theorem segment {a b c : Int} (lo : 0≤i) (hi : i≤n) (h : 0<n)
    (f : 0≤a) (g : 0≤b) (m : n*c=(n-i)*a+i*b) : 0≤c := by
  have z := Int.add_nonneg (Int.mul_nonneg (show 0≤n-i by omega) f) (Int.mul_nonneg lo g)
  rw [←m] at z
  by_cases s : c<0
  · have := Int.mul_lt_mul_of_pos_left s h;omega
  omega

theorem along (v : Lane.tests r t p q w x b)
    (y : Lane.tests r t p q w (x-n*(q-w)) (b+n*(q-p))) (lo : 0≤i) (hi : i≤n) :
    Lane.tests r t p q w (x-i*(q-w)) (b+i*(q-p)) := by
  by_cases a : n≤0
  · rw [show i=0 by omega,Int.zero_mul,Int.zero_mul,Int.sub_zero,Int.add_zero];exact v
  have h : 0<n := by omega
  unfold Lane.tests at *
  dsimp only at v y ⊢
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := v
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩ := y
  have mid {a b c d f g : Int} (u : a≤b) (v : c≤d)
      (m : n*(g-f)=(n-i)*(b-a)+i*(d-c)) : f≤g := by
    have := segment lo hi h (show 0≤b-a by omega) (show 0≤d-c by omega) m;omega
  exact ⟨mid a1 b1 (by grind),mid a2 b2 (by grind),mid a3 b3 (by grind),
    mid a4 b4 (by grind),mid a5 b5 (by grind),mid a6 b6 (by grind),mid a7 b7 (by grind),
    mid a8 b8 (by grind),mid a9 b9 (by grind),mid a10 b10 (by grind)⟩
end E612.Chords
