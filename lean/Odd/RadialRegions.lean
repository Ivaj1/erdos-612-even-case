import Odd.RadialLedger
import Odd.JumpHull

/-! Exact regional tests for a two-coordinate correction. Use the actual
fibres of a transition, including their gaps and the boundary of each
price piece. At each pair of active labels only a maximizing rank is
needed. A fourth integer coordinate accounts for the entire nonlinear
part of the price difference. -/
namespace E612.Odd.Radial
open Port Jump Finset
set_option maxHeartbeats 4000000

variable {L H t r : ℕ} {M : Model} {g : ℕ → ℝ} {i j : Label} {a b c : Letter}

def delta (H t : ℕ) (a b c : Letter) := phi H t a b - phi H t b c

def value (H t : ℕ) (M : Model) (g : ℕ → ℝ) (r : ℕ) : Rate :=
  adjust H t (M.value r) g r

def fibre (M : Model) (L H t : ℕ) (i j : Label) (a b c : Letter) (r : ℕ) :=
  On L H t a b c r ∧ M.label r a b=i ∧ M.label r b c=j

/-- The residual up to an additive term independent of rank in a fibre. -/
def score (M : Model) (g : ℕ → ℝ) (i j : Label) (d : ℤ) (r : ℕ) : ℝ :=
  ((M.plane i).k - (M.plane j).k)*r + d*g r

def top (M : Model) (g : ℕ → ℝ) (L H t : ℕ) (i j : Label) (a b c : Letter) (r : ℕ) :=
  fibre M L H t i j a b c r ∧ ∀ u, fibre M L H t i j a b c u →
    score M g i j (delta H t a b c) u ≤ score M g i j (delta H t a b c) r

theorem attain (f : fibre M L H t i j a b c r) (g : ℕ → ℝ) :
    ∃ u, top M g L H t i j a b c u := by
  classical
  let S := (range (H+1)).filter (fibre M L H t i j a b c)
  have mem (v : ℕ) : v ∈ S ↔ fibre M L H t i j a b c v := by
    simp only [S,mem_filter,mem_range]
    exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le h.1.2.1,h⟩⟩
  obtain ⟨u,h,up⟩ := S.exists_max_image (score M g i j (delta H t a b c))
    ⟨r,(mem r).mpr f⟩
  exact ⟨u,(mem u).mp h,fun v e => up v ((mem v).mpr e)⟩

def proj (H t : ℕ) (a b c : Letter) : Point :=
  (a.1,b.1,c.1,(delta H t a b c).natAbs)

def face (M : Model) (g : ℕ → ℝ) (L H t : ℕ) (i j : Label)
    (r : ℕ) (positive : Bool) (x : Point) :=
  ∃ a b c, top M g L H t i j a b c r ∧
    decide (0 ≤ delta H t a b c) = positive ∧ x=proj H t a b c

def linearTest (H t : ℕ) (M : Model) (g : ℕ → ℝ) (i j : Label)
    (r : ℕ) (positive : Bool) : Form :=
  let u := M.plane i
  let v := M.plane j
  ⟨u.c - v.c + (↑(H*t) : ℝ) + (u.k-v.k)*r,
   u.u,u.v-v.u-1,-v.v,if positive then g r else -g r⟩

def Regions (M : Model) (g : ℕ → ℝ) (L H t : ℕ) :=
  ∀ i j r sign x, Corner (face M g L H t i j r sign) x →
    (linearTest H t M g i j r sign).atPt x ≤ 0

def envelope (H t : ℕ) (x : Point) : Point :=
  proj H t (x.2.1,0) (x.2.2.1,0) (x.2.2.2,0)

theorem finite_face (lo : 2≤L) {sign : Bool} (x : Point)
    (h : face M g L H t i j r sign x) : x ∈ (box H t).image (envelope H t) := by
  obtain ⟨a,b,c,⟨⟨⟨l,o⟩,hi,hj⟩,_⟩,_,rfl⟩ := h
  have e : Cell M L H t i j (r,a.1,b.1,c.1) := ⟨a,b,c,l,o,hi,hj,rfl⟩
  exact mem_image.mpr ⟨_,bounded lo _ e,rfl⟩

theorem test_eq (M : Model) (g : ℕ → ℝ) (r H t : ℕ) (a b c : Letter) :
    (linearTest H t M g (M.label r a b) (M.label r b c) r
      (decide (0 ≤ delta H t a b c))).atPt (proj H t a b c) ≤ 0 ↔
      Pays H t (value H t M g r) a b c := by
  let d := delta H t a b c
  have k : (if decide (0 ≤ d) then g r else -g r) * d.natAbs = d * g r := by
    by_cases h : 0 ≤ d
    · simp [h,abs_of_nonneg (show (0:ℝ)≤d by exact_mod_cast h),mul_comm]
    · have n : (d : ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
      simp [h,abs_of_neg n,mul_comm]
  simp only [Form.atPt,linearTest,proj,Pays,value,adjust,Model.value]
  unfold d at k
  rw [k]
  unfold delta
  rw [Int.cast_sub]
  constructor <;> intro h <;> linarith only [h]

theorem transfer {u : ℕ} (hit : fibre M L H t i j a b c r)
    (mx : top M g L H t i j a b c u) (test : Pays H t (value H t M g u) a b c) :
    Pays H t (value H t M g r) a b c := by
  have cst := mx.2 r hit
  simp only [score,delta,Int.cast_sub] at cst
  simp only [Pays,value,adjust,Model.value,mx.1.2.1,mx.1.2.2] at test
  simp only [Pays,value,adjust,Model.value,hit.2.1,hit.2.2]
  linarith only [cst,test]

theorem regions_iff (lo : 2≤L) :
    Regions M g L H t ↔ ∀ r, L≤r → r≤H → Port.Good H r t (value H t M g r) := by
  constructor
  · intro ok r l _ a b c e
    let i := M.label r a b
    let j := M.label r b c
    have hit : fibre M L H t i j a b c r := ⟨⟨l,e⟩,rfl,rfl⟩
    obtain ⟨u,mx⟩ := attain hit g
    apply transfer hit mx
    rw [←test_eq,mx.1.2.1,mx.1.2.2]
    let sign := decide (0≤delta H t a b c)
    have f : face M g L H t i j u sign (proj H t a b c) := ⟨a,b,c,mx,rfl,rfl⟩
    obtain ⟨p,corner,h⟩ := support (linearTest H t M g i j u sign) (finite_face lo) f
    exact h.trans (ok i j u sign p corner)
  rintro yes i j r sign x ⟨⟨a,b,c,⟨⟨⟨l,e⟩,hi,hj⟩,_⟩,eq,hx⟩,_⟩
  subst x sign i j
  exact (test_eq _ _ _ _ _ _ _ _).mpr (yes r l e.1 _ _ _ e)

theorem regions_all (lo : 2≤L) (ht : 0<t) (g : ℕ → ℝ) :
    (∃ M, Regions M g L H t) ↔ ∀ r, L≤r → r≤H → Eventual r (t*(3*r-1)) := by
  constructor
  · rintro ⟨M,ok⟩ r l u
    have hr := lo.trans l
    exact (eventual_iff hr).mpr (Port.sufficient hr ht rfl u _ ((regions_iff lo).mp ok r l u))
  intro yes
  obtain ⟨M,hM⟩ := (vertices_all lo ht).mpr yes
  let N : Model := ⟨fun r a b => (r,a,b),fun j =>
    ⟨M.value j.1 j.2.1 j.2.2 - (phi H t j.2.1 j.2.2:ℝ)*g j.1,0,0,0⟩⟩
  refine ⟨N,(regions_iff lo).mpr ?_⟩
  intro r l u
  have e : value H t N g r = M.value r := by
    funext a b
    simp [value,adjust,N,Model.value]
  rw [e]
  exact (vertices_iff lo).mp hM r l u

end E612.Odd.Radial
