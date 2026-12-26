import Odd.GullySegments

/-! Relative cuts. A natural number encodes a nonempty run length and a
four-bit slope selector. The actual inequalities, including the last endpoint
of every run, must still be discharged. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open Fixed
set_option maxHeartbeats 3200000
variable {G : ℕ → ℕ → ℚ} {a b p q w z x l h : ℕ}

def slope (a k : ℕ) : ℚ :=
  let u := (a:ℚ)
  let v : List ℚ := [0,-((43*a/100:ℕ):ℚ),-((a/4:ℕ):ℚ),-((a/8:ℕ):ℚ),
    -((a/16:ℕ):ℚ),-((a/32:ℕ):ℚ),-((a/64:ℕ):ℚ),-1,1,(a/64:ℕ),
    (a/32:ℕ),(a/16:ℕ),(a/8:ℕ),(a/4:ℕ),(a/2:ℕ),(85*a/100:ℕ)]
  v.getD k 0 / u

def decode (a : ℕ) : ℕ → List ℕ → Cuts
  | _, [] => []
  | start, n::rest =>
    let last := start+n/16
    (last,some (slope a (n%16))) :: decode a (last+1) rest

def budget (a p q w : ℕ) : ℚ :=
  (p:ℚ)+q+w-27-((q-9:ℕ):ℚ)/a

theorem paid_iff (ha : 0<a) :
    Paid G a x (z+p-q) (x+w-q) z p q w ↔ changeAt G p q w x z ≤ budget a p q w := by
  unfold Paid changeAt budget
  have pa : (0:ℚ)<a := by exact_mod_cast ha
  symm
  rw [le_sub_iff_add_le,←mul_le_mul_iff_right₀ pa,mul_add,mul_div_cancel₀ _ pa.ne']

theorem unitWords {m : ℚ} {i : ℕ} (all : ∀ x, i≤x → x≤h → changeAt G p q w x z ≤ m) :
    ∃ words, Covers G p q w z m h i (decode a i words) := by
  by_cases e : i≤h
  · obtain ⟨c,u⟩ := unitWords (i:=i+1) (fun x li hi => all x (by omega) hi)
    refine ⟨0::c,?_⟩
    rw [decode]
    change Covers _ _ _ _ _ _ _ _ ((i,some (slope a 0))::decode a (i+1) c)
    rw [Covers.eq_def]
    refine ⟨le_rfl,e,?_,u⟩
    change Tilt G p q w z i i m (slope a 0)
    intro _
    simpa [dst,src,changeAt] using all i le_rfl e
  exact ⟨[],by rw [decode,Covers];omega⟩
termination_by h+1-i
decreasing_by omega

/-- Every nonempty row is a single interval by Edges.mem. An empty
row has no Edges. No maxima, range claims, or boolean results are
taken on trust. -/
structure Coded (a b : ℕ) (G : ℕ → ℕ → ℚ) : Prop extends Smooth G where
  size : ∀ x L, 8*|G x L| ≤ max 0 (reach a (degree a) x L-17)
  plans : ∀ {p q w z l h}, Scheduled a b p q w → Edges a b p q w z l h →
    ∃ words, Covers G p q w z (budget a p q w) h l (decode a l words)

theorem coded_iff (ha : 193≤a) (ab : a≤b) : Block a b G ↔ Coded a b G := by
  have h : 0<a := by omega
  constructor
  · intro g
    refine ⟨g.toSmooth,g.size,?_⟩
    intro p q w z l h' t e
    exact unitWords (fun _ left right => (paid_iff h).mp (slot_paid g t (e.mem.mpr ⟨left,right⟩).1))
  intro g
  apply (leaders_iff ha ab).mpr
  refine ⟨g.toSmooth,g.size,?_⟩
  intro p q w x z t u k _
  have active : Active a b p q w x z := ⟨u,k⟩
  obtain ⟨l,h',e⟩ := endpoints active
  obtain ⟨words,c⟩ := g.plans t e
  have v := e.mem.mp active
  exact (paid_iff h).mpr (c.bound g.toSmooth v.1 v.2)
theorem Coded.claim {r d : ℕ} (plans : Coded a b G) (ha : 193≤a)
    (lo : a≤r) (hi : r≤b) (hd : d=9*(3*r-1)) : Claim r d :=
  ((coded_iff ha (lo.trans hi)).mpr plans).claim ha lo hi hd

end E612.Odd.Cross.Strip.Slab.Gully
