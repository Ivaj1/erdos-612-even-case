import Odd.PortData8
import Odd.PortData9

/-! Rank-dependent prices on the exact local domain. Only the two
extreme active ranks per triple need to pay. The intervening domain
need not be connected. -/
namespace E612.Odd.Port
open Finset
variable {r H L t J M : ℕ} {a b c : Letter}

def translate (j : ℕ) (a : Letter) : Letter := (a.1+j,a.2)

theorem restrict (lo : L ≤ M) (hi : J ≤ H) (h : Common L H t) : Common M J t := by
  obtain ⟨P,h⟩ := h
  let j := (H-J)*t
  refine ⟨fun a b => P (translate j a) (translate j b),?_⟩
  rintro r lb ub a b c ⟨_,x,y,z,e⟩
  have bal : (H-r)*t = (J-r)*t+j := by unfold j;rw [← Nat.add_mul];congr 1;omega
  have tr : Active H r t (translate j a) (translate j b) (translate j c) := by
    unfold Active
    simp only [translate,bal,Nat.add_sub_add_right]
    exact ⟨ub.trans hi,by omega,by omega,by omega,e⟩
  have yes := h r (lo.trans lb) (ub.trans hi) _ _ _ tr
  have eq : H*t = J*t+j := by unfold j;rw [← Nat.add_mul,Nat.add_sub_of_le hi]
  unfold Pays at *
  rw [eq,Nat.cast_add] at yes
  change _ ≤ _ + (↑(b.1+j) : ℝ) at yes
  rw [Nat.cast_add] at yes
  dsimp only
  linarith only [yes]

theorem obstruction_band (lo : L ≤ 193) (hi : 249 ≤ H) (ht : t=8 ∨ t=9) :
    ¬Common L H t := by
  intro h
  have k := restrict lo hi h
  rcases ht with rfl|rfl
  · exact excluded8 k
  exact excluded9 k

def linear (A B : Rate) (r : ℕ) : Rate := fun a b => A a b+(r : ℝ)*B a b
def On (L H t : ℕ) (a b c : Letter) (r : ℕ) := L ≤ r ∧ Active H r t a b c

def Extreme (L H t : ℕ) (a b c : Letter) (r : ℕ) :=
  On L H t a b c r ∧
   ((∀ j, On L H t a b c j → r ≤ j) ∨ (∀ j, On L H t a b c j → j ≤ r))

def Ends (L H t : ℕ) (A B : Rate) :=
  ∀ a b c r, Extreme L H t a b c r → Pays H t (linear A B r) a b c

theorem ends_iff (A B : Rate) : Ends L H t A B ↔
    ∀ r, L ≤ r → r ≤ H → Good H r t (linear A B r) := by
  classical
  constructor
  · intro test r lb ub a b c hit
    let s := (range (H+1)).filter (On L H t a b c)
    have mem (j : ℕ) : j ∈ s ↔ On L H t a b c j := by
      simp only [s,mem_filter,mem_range]
      exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le h.2.1,h⟩⟩
    have hr := (mem r).mpr ⟨lb,hit⟩
    have ne : s.Nonempty := ⟨r,hr⟩
    have start := test a b c (s.min' ne) ⟨(mem _).mp (min'_mem _ _),
      .inl fun j hj => min'_le _ _ ((mem j).mpr hj)⟩
    have stop := test a b c (s.max' ne) ⟨(mem _).mp (max'_mem _ _),
      .inr fun j hj => le_max' _ _ ((mem j).mpr hj)⟩
    unfold Pays linear at *
    rcases le_total (B a b) (B b c) with l | l
    · have h : (s.min' ne : ℝ) ≤ r := by exact_mod_cast min'_le s _ hr
      linarith only [start,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr l)]
    have h : (r : ℝ) ≤ s.max' ne := by exact_mod_cast le_max' s _ hr
    linarith only [stop,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr l)]
  exact fun h a b c r he => h r he.1.1 he.1.2.1 a b c he.1.2

theorem interval (lo : 2 ≤ L) (pos : 1 ≤ t) (A B : Rate) (ok : Ends L H t A B)
    (lb : L ≤ r) (ub : r ≤ H) : Claim r (t*(3*r-1)) :=
  sufficient (lo.trans lb) pos rfl ub _ ((ends_iff A B).mp ok r lb ub)

theorem needs_slope (lo : L ≤ 193) (hi : 249 ≤ H) (ht : t=8 ∨ t=9) (A : Rate) :
    ¬ Ends L H t A (fun _ _ => 0) := by
  intro ok
  have g := (ends_iff _ _).mp ok
  apply obstruction_band lo hi ht
  refine ⟨A,fun r l h => ?_⟩
  have e : linear A (fun _ _ => 0) r = A := by funext a b; simp [linear]
  rw [← e];exact g r l h
end E612.Odd.Port
