import FernCliff
import HazelCycle
import LindenLift
import OrielObstacle
import MyrtleJoint
import SorrelExample

/- Common interface for the six notes. The public graph reduction is external. -/
namespace E612.IntervalAudit
open HalfCore Ivy
variable {r t k : Int} {n : Nat} {a u : HalfCore.Seq}

theorem broadNine (hr : 16 ≤ r) (g : Input r 9 n a u) (i : Nat)
    (h : ∀ j, j ≤ n → a (i+3*j) ≤ r+4+(2*r-1)/6) :
    9*r*n ≤ total a 0 n := by
  apply Fern.repeated hr g (i+n) (by have := g.len; omega)
  intro j hj
  rw [show i+n+3*j = i+3*j+n by omega, g.width]
  unfold Fern.broad
  have := h j hj
  omega

theorem markedNine (hr : 16 ≤ r) (g : Input r 9 n a u)
    (h : ∀ i, ∃ j, i ≤ j ∧ j < i+3*((r+24)/64).toNat ∧ a j ≤ r-6) :
    9*r*n ≤ total a 0 n := by
  exact Fern.intervals hr g _ (by unfold Fern.short; omega) h

theorem eightWindow (g : Input 12 10 n a u) (bad : total a 0 n < 120*n) :
    ∃ i, i < n ∧ ∀ j : Nat, j < 8 → 6 ≤ a (i+j) := by
  apply Classical.byContradiction
  intro h
  have cover (i : Nat) : ∃ j, i ≤ j ∧ j < i+8 ∧ a j ≤ 5 := by
    apply Classical.byContradiction
    intro miss
    apply h
    refine ⟨i%n, Nat.mod_lt _ g.len, ?_⟩
    intro j hj
    have e := periodMul g.width (i%n+j) (i/n)
    rw [show i%n+j+n*(i/n)=i+j by rw [Nat.add_right_comm,Nat.mod_add_div]] at e
    rw [← e]
    by_cases v : a (i+j) ≤ 5
    · exact False.elim (miss ⟨i+j, by omega, by omega, v⟩)
    omega
  have := Hazel.eight g cover
  omega

theorem asInput (w : Linden.Exact r t k) :
    ∃ n a u, Input r t n a u ∧ total a 0 n - t*r*n = -k := by
  obtain ⟨n,a,u,p,pa,pu,v,z,e,c,l⟩ := w
  exact ⟨n,a,u,⟨p,pa,pu,v,z,e,c⟩,by omega⟩

theorem negativeFamilies (hk : 0 < k) :
    (57 ≤ r → ∃ n a u, Input r (12*k) n a u ∧ total a 0 n - (12*k)*r*n = -k) ∧
    (58 ≤ r → ∃ n a u, Input r (14*k) n a u ∧ total a 0 n - (14*k)*r*n = -k) := by
  rw [Int.mul_comm 12 k, Int.mul_comm 14 k]
  exact ⟨fun h => asInput ((Linden.sharp hk).1 h), fun h => asInput ((Linden.sharp hk).2 h)⟩

theorem wideNine (hr : 320 ≤ r) (g : Input r 9 n a u)
    (h : ∀ i, r-5 ≤ a i) :
    9*r*n ≤ total a 0 n :=
  Oriel.allWide hr g.len g.width g.delta h g.pos g.rule g.contacts

theorem fourEnds (hr : 320 ≤ r) (g : Input r 9 n a u)
    (wide : ∀ i, 2*(a i + a (i+1)) < 27*r-9 → 2*(a (i+3)+a (i+4)) < 27*r-9 →
      r-5 ≤ a i ∧ r-5 ≤ a (i+1) ∧ r-5 ≤ a (i+3) ∧ r-5 ≤ a (i+4)) :
    9*r*n ≤ total a 0 n := by
  by_cases b : total a 0 n < 9*r*n
  · obtain ⟨i,h,j,s⟩ := (Oriel.mixed hr g b).1
    have := wide i h j
    omega
  omega

theorem eightBudget (hr : 200 ≤ r) (g : Input r 8 n a u)
    (h : 198*Myrtle.units r a u n ≤ ((r:Rat)-4)*Myrtle.runs r a u n) :
    8*r*n ≤ total a 0 n :=
  Myrtle.average hr g.len g.width g.delta (fun i => (g.size i).1) g.pos g.rule g.contacts h

open Sorrel

theorem cutoff (i : Nat) :
    low t r u i ↔ (if r = 16 then excess t (u (i+1)) (u (i+2)) (u (i+3)) ≤ 1
      else excess t (u (i+1)) (u (i+2)) (u (i+3)) ≤ 0) := by
  unfold Sorrel.low Sorrel.threshold excess
  split <;> omega

theorem bothCredits (i : Nat) (v : Charge) (h : interior t r n a u i)
    (x : ¬Past t r n a u i) (y : ¬Ahead t r a u (i+3)) :
    due t r n a u v i =
      56*(3*r-1)*excess t (u (i+1)) (u (i+2)) (u (i+3)) +
      v (a (i+1)) (a i) + v (a (i+3)) (a (i+4)) := by
  simp [due, h, x, y]

theorem signedBalance (ht : t=8 ∨ t=9) (hr : 16 ≤ r) (g : Input r t n a u) :
    retained t r n a u (margin0 t r) ≤ (3*(r:Rat)-1)*((total a 0 n:Rat)-t*r*n) :=
  Sorrel.transport ht hr g.len g.width g.delta (fun i => (g.size i).1) g.pos g.rule g.contacts

theorem scaleEight (r : Int) :
    scaled (bottom 8 r) = ((r:Rat)*r-22*r+25)/12 := by
  unfold scaled bottom floor8
  simp
  grind

theorem scaleNine (r : Int) :
    scaled (bottom 9 r) =
      min (3*(r:Rat)*r-11*r+566) (9*(r:Rat)*r-235*r+232)/84 := by
  have h (x y : Int) : ((min x y : Int) : Rat) = min (x:Rat) (y:Rat) := by
    simp [Int.min_def,Rat.min_def,Rat.intCast_le_intCast]
    split <;> rfl
  unfold scaled bottom floor9
  simp only [show (9:Int) ≠ 8 by decide, ↓reduceIte]
  simp [h]
  grind

theorem uniformBalance (ht : t=8 ∨ t=9) (hr : 26 ≤ r) (g : Input r t n a u) :
    ((r:Rat)-1/3)*net t r n a u + 2*scaled (bottom t r)*blocks t r n a u ≤
    (3*(r:Rat)-1)*((total a 0 n:Rat)-t*r*n) :=
  Sorrel.uniform ht hr g.len g.width g.delta (fun i => (g.size i).1) g.pos g.rule g.contacts

theorem netSign (ht : t=8 ∨ t=9) (hr : 26 ≤ r) (g : Input r t n a u)
    (h : 0 ≤ net t r n a u) : t*r*n ≤ total a 0 n :=
  Sorrel.noLoss ht hr g.len g.width g.delta (fun i => (g.size i).1) g.pos g.rule g.contacts h

end E612.IntervalAudit

#check @E612.IntervalAudit.broadNine
#print axioms E612.IntervalAudit.broadNine
#check @E612.IntervalAudit.markedNine
#print axioms E612.IntervalAudit.markedNine
#check @E612.IntervalAudit.eightWindow
#print axioms E612.IntervalAudit.eightWindow
#check @E612.IntervalAudit.asInput
#print axioms E612.IntervalAudit.asInput
#check @E612.IntervalAudit.negativeFamilies
#print axioms E612.IntervalAudit.negativeFamilies
#check @E612.IntervalAudit.wideNine
#print axioms E612.IntervalAudit.wideNine
#check @E612.IntervalAudit.fourEnds
#print axioms E612.IntervalAudit.fourEnds
#check @E612.IntervalAudit.eightBudget
#print axioms E612.IntervalAudit.eightBudget
#check @E612.IntervalAudit.cutoff
#print axioms E612.IntervalAudit.cutoff
#check @E612.IntervalAudit.bothCredits
#print axioms E612.IntervalAudit.bothCredits
#check @E612.IntervalAudit.signedBalance
#print axioms E612.IntervalAudit.signedBalance
#check @E612.IntervalAudit.scaleEight
#print axioms E612.IntervalAudit.scaleEight
#check @E612.IntervalAudit.scaleNine
#print axioms E612.IntervalAudit.scaleNine
#check @E612.IntervalAudit.uniformBalance
#print axioms E612.IntervalAudit.uniformBalance
#check @E612.IntervalAudit.netSign
#print axioms E612.IntervalAudit.netSign
