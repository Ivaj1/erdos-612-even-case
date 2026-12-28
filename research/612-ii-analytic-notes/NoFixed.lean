import Adaptive
/-!
Even allowing real cyclic contacts at all six positions, one fixed
adaptive profile cannot serve all words of a rank. The witnesses have
a positive total surplus. This does not refute the word-dependent test.
-/
namespace E612.Fixed
open Seams Contacts Adaptive
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r x : Int} {f : Int → Rat} {C : Rat}
abbrev d (r : Int) := 27*r-9
abbrev Y (r x : Int) := 27*r-2-x
abbrev P (r x : Int) := d r+1+x
abbrev W (r x : Int) := d r+x-5
abbrev Z (r x : Int) := d r+x-13

-- The cyclic list is (2d,1,x,Y,9,x-14). The caps are (Z,P,8,16,2,W).
def valid (r x : Int) : Prop :=
  Step r 1 x (Y r x) 9 (x-14) 8 16 2 ∧
  2*d r+1+x=d r+P r x ∧ 9+(x-14)+2*d r=d r+W r x ∧
  (x-14)+2*d r+1=d r+Z r x ∧
  2*d r+1+x+Y r x+9+(x-14)>6*9*r ∧
  Count 1 (P r x) 1 ∧ Count (x-14) (W r x) 1 ∧ Count (2*d r) (Z r x) 2 ∧
  test r (2*d r) 1 x (Z r x) (P r x) 8 1 ∧
  test r 9 (x-14) (2*d r) 2 (W r x) (Z r x) 1 ∧
  test r (x-14) (2*d r) 1 (W r x) (Z r x) (P r x) 2 ∧
  ∃ i k : Int, Count x 8 i ∧ Count (Y r x) 16 k ∧ Count 9 2 5 ∧
  test r 1 x (Y r x) (P r x) 8 16 i ∧ test r x (Y r x) 9 8 16 2 k ∧
  test r (Y r x) 9 (x-14) 16 2 (W r x) 5

theorem real (hr : 119≤r) (l : 15≤x) (u : x≤5*r-7) : valid r x := by
  have j : Step r 1 x (Y r x) 9 (x-14) 8 16 2 := by
    constructor <;> try unfold lit
    all_goals try unfold Y
    all_goals omega
  have e : 2*d r≤(2*r-1)*Z r x := by
    have := Int.mul_le_mul_of_nonneg_right (show 2≤2*r-1 by omega) (show 0≤Z r x by unfold Z d; omega)
    unfold Z d at *
    omega
  have t : x-14≤(2*r-2)*W r x ∧ 1≤(2*r-2)*P r x := by
    have := Int.mul_le_mul_of_nonneg_right (show 1≤2*r-2 by omega) (show 0≤W r x by unfold W d; omega)
    have := Int.mul_le_mul_of_nonneg_right (show 1≤2*r-2 by omega) (show 0≤P r x by unfold P d; omega)
    unfold W P d at *
    omega
  have cx : Count x 8 ((x+7)/8) := by unfold Count; omega
  have cy : Count (Y r x) 16 ((Y r x+15)/16) := by unfold Count Y; omega
  have cz : Count 9 2 5 := by unfold Count; omega
  have v : 1≤r*P r x ∧ x-14≤r*W r x := by
    have := Int.mul_le_mul_of_nonneg_right (show 1≤r by omega) (show 0≤W r x by unfold W d; omega)
    have := Int.mul_le_mul_of_nonneg_right (show 1≤r by omega) (show 0≤P r x by unfold P d; omega)
    unfold W P d at *
    omega
  have k := (criterion r 1 x (Y r x) 9 (x-14) (P r x) 8 16 2 (W r x) (5*r-7)
    _ _ _ (by omega) (by omega) (by omega) (by unfold Y; omega) cx cy cz (by omega)
    (by unfold P d; omega) (by unfold W d; omega) v.1 v.2).mpr (by unfold sides; omega)
  refine ⟨j,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,_,_,cx,cy,cz,k⟩
  all_goals simp only [Count,test,W,P,Z,d,Y] at * <;> omega

theorem series (n : Nat) (top : 22*(n:Int)≤5*r-7)
    (h : ∀ x, 15≤x → x≤5*r-7 → 1≤f (x-1)-f (x-23)) :
    (n:Rat)≤f (22*n-8)-f (-8) := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have t := ih (by omega)
    have b := h (22*n+15) (by omega) (by omega)
    rw [show 22*(n:Int)+15-1=22*((n+1:Nat):Int)-8 by omega,
      show 22*(n:Int)+15-23=22*(n:Int)-8 by omega] at b
    grind

theorem no_fixed (g : Profile r f C) :
    ∃ x, valid r x ∧ 12*(cost r 8 16 2:Rat) < priceR r f (x-14) 9-priceR r f x 1 := by
  have t : ∃ x, 15≤x ∧ x≤5*r-7 ∧ f (x-1)-f (x-23)<1 := by
    by_cases t : ∃ x, 15≤x ∧ x≤5*r-7 ∧ f (x-1)-f (x-23)<1
    · exact t
    have hr := g.hr
    let n := ((5*r-7)/22).toNat
    have h := series (r:=r) (f:=f) n (by unfold n; omega) (by
      intro x l v
      by_cases bad : f (x-1)-f (x-23)<1
      · exact False.elim (t ⟨x,l,v,bad⟩)
      grind)
    have := g.size (22*n-8)
    have := g.size (-8)
    have := Rat.intCast_le_intCast.mpr (show 5*r-28≤22*(n:Int) by unfold n; omega)
    have u : 5*(r:Rat)-28≤22*C := by grind
    have := Rat.intCast_le_intCast.mpr hr
    have := Rat.mul_le_mul_of_nonneg_left u (show 0≤3*(r:Rat)-1 by grind)
    have := g.budget
    have := Endpoint.sq ((r:Rat)-119)
    grind
  obtain ⟨x,l,u,b⟩ := t
  have a := real g.hr l u
  have h := a.1
  have j := Bands.deep (flip h) g.hr (by decide)
  rw [show Bands.slack r 9 (x-14)=Bands.slack r (x-14) 9 by unfold Bands.slack room2; omega] at j
  refine ⟨x,a,?_⟩
  rw [inward g h.start h.hx h.hL (Bands.deep h g.hr (by decide)),
      inward g h.finish h.hR h.hz j]
  have := Rat.intCast_le_intCast.mpr g.hr
  have := Rat.mul_lt_mul_of_pos_left b (show 0<3*(r:Rat)-1 by grind)
  unfold base cost
  rw [show x-14-9=x-23 by omega]
  grind
end E612.Fixed

