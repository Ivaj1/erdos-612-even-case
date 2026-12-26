import Odd.GullyHull

/-! Horizontal coverage by intervals. A segment can be checked either
from two endpoint prices using Smooth.right or from the extrema after a
common affine adjustment. All segments can point to one legal anchor
for their triple. The anchor need not pass the tightness test. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open Fixed Finset
set_option maxHeartbeats 4000000
variable {a b p q w x z l h : ℕ} {G : ℕ → ℕ → ℚ} {m : ℚ}

def src (G : ℕ → ℕ → ℚ) (p q z x : ℕ) := G x (z+p-q)
def dst (G : ℕ → ℕ → ℚ) (w q z x : ℕ) := G (x+w-q) z

/-- The two opposite choices of endpoints use different one-sided slopes. -/
def Corners (G : ℕ → ℕ → ℚ) (p q w z l h : ℕ) (m : ℚ) : Prop :=
  0<l ∧ q<l+w ∧ 0<z ∧ q<z+p ∧
  (100*(dst G w q z l-src G p q z h)+85*(h-l:ℚ) ≤ 100*m ∨
   100*(dst G w q z h-src G p q z l)+43*(h-l:ℚ) ≤ 100*m)

theorem Corners.bound (s : Smooth G) (c : Corners G p q w z l h m)
    (lo : l≤x) (hi : x≤h) : changeAt G p q w x z ≤ m := by
  obtain ⟨ll,rl,zp,pl,e⟩ := c
  have ul := s.right (show 0<l+w-q by omega) zp (x-l)
  have ur := s.right (show 0<x+w-q by omega) zp (h-x)
  have vl := s.right ll (show 0<z+p-q by omega) (x-l)
  have vr := s.right (show 0<x by omega) (show 0<z+p-q by omega) (h-x)
  rw [show l+w-q+(x-l)=x+w-q by omega,Nat.cast_sub lo] at ul
  rw [show x+w-q+(h-x)=h+w-q by omega,Nat.cast_sub hi] at ur
  rw [Nat.add_sub_of_le lo,Nat.cast_sub lo] at vl
  rw [Nat.add_sub_of_le hi,Nat.cast_sub hi] at vr
  unfold src dst at e
  unfold changeAt
  rcases e with e|e
  · linarith only [e,ul.2,vr.2]
  linarith only [e,ur.1,vl.1]

/-- An extremum is taken on the actual price function. Nothing supplied
by the producer of a list of breakpoints is trusted as an extremum. -/
def Tilt (G : ℕ → ℕ → ℚ) (p q w z l h : ℕ) (m c : ℚ) : Prop :=
  ∀ e : l≤h,
    (Icc l h).sup' (nonempty_Icc.mpr e) (fun t => dst G w q z t-c*t) -
      (Icc l h).inf' (nonempty_Icc.mpr e) (fun t => src G p q z t-c*t) ≤ m

theorem Tilt.bound {c : ℚ} (t : Tilt G p q w z l h m c)
    (lo : l≤x) (hi : x≤h) : changeAt G p q w x z ≤ m := by
  have mem : x∈Icc l h := mem_Icc.mpr ⟨lo,hi⟩
  have e := le_sup' (fun t => dst G w q z t-c*t) mem
  have f := inf'_le (fun t => src G p q z t-c*t) mem
  change dst G w q z x-src G p q z x ≤ m
  linarith only [e,f,t (lo.trans hi)]

abbrev Cuts := List (ℕ × Option ℚ)

/-- Inclusive right endpoint and optional tilt, in increasing order. -/
def Covers (G : ℕ → ℕ → ℚ) (p q w z : ℕ) (m : ℚ) (h : ℕ) : ℕ → Cuts → Prop
  | l, [] => h<l
  | l, (k,c)::rest =>
    l≤k ∧ k≤h ∧ (match c with
      | none => Corners G p q w z l k m
      | some v => Tilt G p q w z l k m v) ∧ Covers G p q w z m h (k+1) rest

theorem Covers.bound {cuts : Cuts} (s : Smooth G)
    (u : Covers G p q w z m h l cuts) (lo : l≤x) (hi : x≤h) : changeAt G p q w x z ≤ m := by
  induction cuts generalizing l with
  | nil => rw [Covers] at u;omega
  | cons head rest ih =>
    obtain ⟨k,c⟩ := head
    rw [Covers.eq_def] at u
    obtain ⟨_,_,seg,more⟩ := u
    by_cases t : x≤k
    · cases c with
      | none => exact Corners.bound s seg lo t
      | some v => exact Tilt.bound (c:=v) seg lo t
    exact ih more (by omega)

theorem unitCover {l : ℕ} (all : ∀ i, l ≤ i → i ≤ h → changeAt G p q w i z ≤ m) :
    ∃ cuts, Covers G p q w z m h l cuts := by
  by_cases e : l≤h
  · obtain ⟨c,u⟩ := unitCover (l:=l+1) (fun i li hi => all i (by omega) hi)
    refine ⟨(l,some 0)::c,?_⟩
    rw [Covers.eq_def]
    refine ⟨le_rfl,e,?_,u⟩
    change Tilt G p q w z l l m 0
    intro _
    simpa [dst,src,changeAt] using all l le_rfl e
  exact ⟨[],by rw [Covers];omega⟩
termination_by h+1-l
decreasing_by omega

/-- There are two certificates for each nonempty scheduled triple.
One legal point is paid and the intervals are bounded by its change. -/
structure Segmented (a b : ℕ) (G : ℕ → ℕ → ℚ) : Prop extends Smooth G where
  size : ∀ x L, 8*|G x L| ≤ max 0 (reach a (degree a) x L-17)
  plans : ∀ {p q w}, Scheduled a b p q w → (∃ x z, Active a b p q w x z) →
    ∃ i j, Slot a b p q w i j ∧ Paid G a i (j+p-q) (i+w-q) j p q w ∧
      ∀ {z l h}, Edges a b p q w z l h → ∃ cuts,
        Covers G p q w z (changeAt G p q w i j) h l cuts

theorem segmented_iff (ha : 193≤a) (ab : a≤b) : Block a b G ↔ Segmented a b G := by
  constructor
  · intro v
    refine ⟨v.toSmooth,v.size,?_⟩
    rintro p q w t ⟨x,z,k⟩
    obtain ⟨i,j,u,leader,_⟩ := leader_exists (changeAt G p q w) (S:=Slot a b p q w)
      (m:=width b) (fun _ _ e => ⟨e.xb,e.zb⟩) k.1
    refine ⟨i,j,u,slot_paid v t u,?_⟩
    intro y l h e
    exact unitCover (fun r a b => (leader r y (e.mem.mpr ⟨a,b⟩).1).1)
  intro v
  apply (leaders_iff ha ab).mpr
  refine ⟨v.toSmooth,v.size,?_⟩
  intro p q w x z t u tight _
  have k : Active a b p q w x z := ⟨u,tight⟩
  obtain ⟨l,h,e⟩ := endpoints k
  obtain ⟨i,j,_,paid,plans⟩ := v.plans t ⟨x,z,k⟩
  obtain ⟨cuts,c⟩ := plans e
  have le := c.bound v.toSmooth (e.mem.mp k).1 (e.mem.mp k).2
  unfold Paid at paid ⊢
  unfold changeAt at le
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℚ) a)) le_rfl) paid
end E612.Odd.Cross.Strip.Slab.Gully
