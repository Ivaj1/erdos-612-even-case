import HazelSlide
namespace E612.Hazel
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def lane (aa : HalfCore.Seq) (i k : Nat) :=
  ∀ j, j≤k → aa (i+3*j)≤20
def goodGap (aa uu : HalfCore.Seq) (i j : Nat) :=
    j≤i+8 ∨ (∃ k, j=i+3*k ∧ lane aa i k) ∨
       ∃ k, j=i+3*k+2 ∧ (k≤7 ∨ 10*(k+1:Nat)≤sideSum uu i k)
def meter (b l : Int) := (b+2208*(l-865))/30912
def tick (aa uu : HalfCore.Seq) (l : Int) (i : Nat) :=
    meter (book aa uu (Height aa 12 10 10304) i) l

variable {aa uu : HalfCore.Seq} {ii jj : Nat}
variable (e : Field aa uu lev)
include e

theorem run (i k : Nat) (start : 1≤i) (c : lane aa i k) :
    book aa uu lev i≤book aa uu lev (i+3*k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have a:=c 0 (by omega);have b:=c 1 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at a b
    rw [show i+3*(k+1)=i+3+3*k by omega]
    refine Int.le_trans (bridge e i start a b) (ih (i+3) (by omega) ?_)
    intro j z
    rw [show i+3+3*j=i+3*(j+1) by omega]
    exact c _ (by omega)

theorem segment (i j : Nat) (ip : 1≤i) (ij : i<j) (xi : aa i≤5) (xj : aa j≤5)
    (a : goodGap aa uu i j) : book aa uu lev i≤book aa uu lev j := by
  rcases a with s|⟨k,q,d⟩|⟨k,q,d⟩
  · have m : j=i+1 ∨ j=i+2 ∨ j=i+3 ∨ j=i+4 ∨ j=i+5 ∨ j=i+6 ∨ j=i+7 ∨ j=i+8 :=by omega
    rcases m with o|o|o|o|o|o|o|o <;> subst j
    · exact gap1 e i xi xj
    · exact skip e i 0 xi xj (.inl (by decide))
    · exact bridge e i ip (by omega) (by omega)
    · exact gap4 e i xi xj
    · exact skip e i 1 xi xj (.inl (by decide))
    · exact gap6 e i ip xi xj
    · exact gap7 e i xi xj
    exact skip e i 2 xi xj (.inl (by decide))
  · subst j;exact run e i k ip d
  subst j;exact skip e i k xi xj d

omit e in
theorem phase (aa uu : HalfCore.Seq) (i : Nat) (l : Int) (x : aa i=5)
    (a : 12≤aa (i+1) ∧ aa (i+1)≤334) :
    tick aa uu l i=total aa 1 i-120*i+(5*(aa (i+1)-173)+l)/14 := by
  unfold tick meter book Height value raw coin roof
  rw [x,show (5:Int)-5=0 by decide,ite_eq_right (by decide : ¬(0:Int)<0),
    full (show 0≤aa (i+1) by omega)]
  simp only [Int.mul_zero]
  omega

omit e in
theorem tie (l : Int) (g : l=3 ∨ l=10) :
    (5*(62-173)+l)/14+79=(5*(284-173)+l)/14 ∧
    (5*(102-173)+l)/14+51=(5*(244-173)+l)/14 := by omega
end E612.Hazel
