import Odd.Grouped

/-! Store a single bit per unordered pair. A zero tag means inactive.
For active cells the tag is the incoming count, clamped to the range
[1, max 1 (d - internal degree)]. Dominance lets us generate only the
strongest relevant incoming data for each matrix of cross edges. -/
namespace E612.Odd.Profile
open Finset
variable {W d k B p : ℕ}

abbrev Upper (W : ℕ) := {ij : Fin W × Fin W // ij.1 < ij.2}
abbrev Code (W d : ℕ) := (Fin W → Fin (d+1)) × (Upper W → Bool)

def matrix (U : Upper W → Bool) (i j : Fin W) :=
  if h : i < j then U ⟨(i,j),h⟩ else if h : j < i then U ⟨(j,i),h⟩ else false

def decode (b : Code W d) : State W d :=
  (univ.filter (fun i => 0 < (b.1 i).val),matrix b.2,b.1)

def need (a : State W d) (i : Fin W) := max 1 (d-(a.inside i).card)

def tag (a : State W d) (g : Fin W → ℕ) (i : Fin W) :=
  if i ∈ a.cells then min (need a i) (max 1 (g i)) else 0

def pack (hd : 0 < d) (a : State W d) (g : Fin W → ℕ) : Code W d :=
  (fun i => ⟨tag a g i,by unfold tag need; split <;> omega⟩,
   fun e => decide (a.inner e.val.1 e.val.2))

structure Covers (a b : State W d) : Prop where
  cells : b.cells = a.cells
  inner : ∀ i j, b.inner i j ↔ a.inner i j
  back : ∀ i ∈ a.cells, a.back i ≤ b.back i ∨ d ≤ b.back i + (a.inside i).card

theorem Covers.size {a b : State W d} (h : Covers a b) : b.size = a.size :=
  congrArg Finset.card h.cells

theorem Covers.inside {a b : State W d} (h : Covers a b) (i : Fin W) :
    b.inside i = a.inside i := by ext; simp only [State.inside,h.cells,mem_filter,h.inner]

theorem Covers.complete {a b : State W d} (h : Covers a b) (s : Finset (Fin W)) :
    b.complete s ↔ a.complete s := by simp only [State.complete,h.cells,h.inner]

theorem packed (hd : 0 < d) (a : State W d) (g : Fin W → ℕ)
    (h : ∀ i ∈ a.cells, a.back i ≤ g i) : Covers a (decode (pack hd a g)) := by
  constructor
  · ext i
    change i ∈ (univ.filter (fun j => 0 < ((pack hd a g).1 j).val)) ↔ i ∈ a.cells
    simp only [mem_filter,mem_univ,true_and]
    change 0 < tag a g i ↔ i ∈ a.cells
    unfold tag need; split <;> simp_all
  · intro i j
    change (i ≠ j ∧ matrix (fun e => decide (a.inner e.val.1 e.val.2)) i j = true ∧
      matrix (fun e => decide (a.inner e.val.1 e.val.2)) j i = true) ↔ a.inner i j
    rcases lt_trichotomy i j with e|e|e
    · simp [matrix,e,not_lt.mpr e.le,ne_of_lt e]
    · subst j; simp [State.inner]
    · simp [matrix,e,not_lt.mpr e.le,ne_of_gt e]
      exact ⟨State.flip,State.flip⟩
  · intro i hi
    have := h i hi
    change a.back i ≤ tag a g i ∨ d ≤ tag a g i + (a.inside i).card
    unfold tag need; rw [ite_eq_left hi]; omega

def Tight (k : ℕ) (a b : State W d) :=
  ∃ X, Link k a b X ∧
    ∀ j ∈ b.cells, b.back j = min (need b j) (a.incoming X j).card

instance (k : ℕ) (a b : State W d) : Decidable (Tight k a b) := by
  unfold Tight; infer_instance

theorem lift (hd : 0 < d) {a b c : State W d} (h : Covers a c) (e : Step k a b) :
    ∃ y : Code W d, Covers b (decode y) ∧ Tight k c (decode y) := by
  obtain ⟨X,ha,hb,out,inc,clq⟩ := e
  let g := fun i => (a.incoming X i).card
  let y := pack hd b g
  have hy : Covers b (decode y) := packed hd b g (fun i hi => (inc i hi).2)
  have val : ∀ j ∈ (decode y).cells, (decode y).back j =
      min (need (decode y) j) (c.incoming X j).card := by
    intro j hj
    rw [hy.cells] at hj
    have he : c.incoming X j = a.incoming X j := by rw [State.incoming,h.cells]; rfl
    have ep := (inc j hj).1
    change tag b g j = _
    unfold tag need
    rw [ite_eq_left hj,he,hy.inside]
    exact congrArg (min _) (max_eq_right ep)
  refine ⟨y,hy,X,⟨by rwa [h.size],by rwa [hy.size],?_,?_,?_⟩,val⟩
  · intro i hi
    rw [h.cells] at hi
    have eq : (decode y).outgoing X i = b.outgoing X i := by rw [State.outgoing,hy.cells]; rfl
    rw [h.inside,eq]
    have := out i hi
    rcases h.back i hi with he|he <;> omega
  · intro j hj
    rw [val j hj]
    rw [hy.cells] at hj
    have he : c.incoming X j = a.incoming X j := by rw [State.incoming,h.cells]; rfl
    rw [he]
    exact ⟨(inc j hj).1,min_le_right _ _⟩
  · intro s t hs ht
    exact clq s t ((h.complete _).mp hs) ((hy.complete _).mp ht)

def arc (k : ℕ) (a b : Code W d) := Tight k (decode a) (decode b)
instance (k : ℕ) (a b : Code W d) : Decidable (arc k a b) := by unfold arc; infer_instance

theorem reduction (hd : 0 < d) :
    Grouped.Good W d k p B ↔
      ∃ f : Code W d → Fin (B+1), ∀ a b, arc k a b →
       (f a).val + p ≤ (decode a).size + (f b).val := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun a => f (decode a),?_⟩
    rintro a b ⟨X,hX,_⟩
    exact h _ _ ⟨X,hX⟩
  · classical
    rintro ⟨f,h⟩
    let pool := fun a : State W d => univ.filter (fun c : Code W d => Covers a (decode c))
    have ne : ∀ a, (pool a).Nonempty := fun a =>
      ⟨pack hd a a.back,mem_filter.mpr ⟨mem_univ _,packed hd a _ (fun _ _ => le_rfl)⟩⟩
    have best : ∀ a, ∃ x ∈ pool a, ∀ y ∈ pool a, (f y).val ≤ (f x).val :=
      fun a => exists_max_image _ _ (ne a)
    choose m hm best using best
    refine ⟨fun a => f (m a),?_⟩
    intro a b e
    have hc := (mem_filter.mp (hm a)).2
    obtain ⟨y,hy,link⟩ := lift hd hc e
    have ineq := h (m a) y link
    rw [hc.size] at ineq
    exact ineq.trans (Nat.add_le_add_left (best b y (mem_filter.mpr ⟨mem_univ _,hy⟩)) _)

def evaluate (r t : ℕ) :=
  Relax.evaluate (A:=Code (Grouped.span r t) (t*(3*r-1))) (arc (2*r))
    (fun a => (decode a).size) (r*t) (Grouped.height r t)

theorem exact_iff {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ evaluate r t = true := by
  rw [Grouped.good_iff hr ht,reduction (Nat.mul_pos ht (by omega : 0 < 3*r-1)),
    evaluate,Relax.evaluate_iff]

theorem same {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) :
    evaluate r t = relax r t := by
  apply Bool.eq_iff_iff.mpr
  rw [← exact_iff hr ht,← relax_iff hr ht]

end E612.Odd.Profile
