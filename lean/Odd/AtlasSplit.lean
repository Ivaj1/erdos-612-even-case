import Odd.AtlasPlane
/-! Finite subdivision on a collection of rational affine tests. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 3200000
structure Form where
  ev : V → ℚ
  rule : ∀ p q u, ev (mix p q u)=arc (ev p) (ev q) u

def steady (g : Form) (p q : V) := (0≤g.ev p ∧ 0≤g.ev q) ∨ (g.ev p≤0 ∧ g.ev q≤0)
def stable (gs : List Form) (p q : V) := ∀ g∈gs, steady g p q

variable {p q : V} {u : ℚ} {g : Form}
theorem steady.pass (h : steady g p q) (e : 0≤g.ev (mix p q (1/2))) :
    0≤g.ev p ∧ 0≤g.ev q := by
  rw [g.rule,arc] at e
  rcases h with a|a
  · exact a
  constructor <;> linarith [a.1,a.2]

theorem steady.back (h : steady g p q) (e : g.ev (mix p q (1/2))≤0) :
    g.ev p≤0 ∧ g.ev q≤0 := by
  rw [g.rule,arc] at e
  rcases h with a|a
  · constructor <;> linarith [a.1,a.2]
  exact a

theorem steady.split (h : steady g p q) (l : 0≤u) (r : u≤1) :
    steady g p (mix p q u) ∧ steady g (mix p q u) q := by
  unfold steady
  rw [g.rule]
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · have e := add_nonneg (mul_nonneg (sub_nonneg.mpr r) a) (mul_nonneg l b)
    exact ⟨.inl ⟨a,e⟩,.inl ⟨e,b⟩⟩
  have e := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr r) a)
    (mul_nonpos_of_nonneg_of_nonpos l b)
  exact ⟨.inr ⟨a,e⟩,.inr ⟨e,b⟩⟩

theorem root {x y : ℚ} (a : 0<x) (b : y<0) :
    ∃ u, 0≤u ∧ u≤1 ∧ arc x y u=0 := by
  have d : 0<x-y := by linarith
  refine ⟨x/(x-y),div_nonneg a.le d.le,(div_le_one d).mpr (by linarith),?_⟩
  unfold arc;field_simp;ring

theorem split_at (h : ¬steady g p q) :
    ∃ u, 0≤u ∧ u≤1 ∧ g.ev (mix p q u)=0 := by
  unfold steady at h
  by_cases a : 0<g.ev p
  · obtain ⟨u,l,r,e⟩ := root a (show g.ev q<0 by by_contra! e;exact h (.inl ⟨a.le,e⟩))
    exact ⟨u,l,r,by rw [g.rule,e]⟩
  have b : 0<g.ev q := by by_contra! e;exact h (.inr ⟨not_lt.mp a,e⟩)
  obtain ⟨u,l,r,e⟩ := root b (show g.ev p<0 by by_contra! e;exact h (.inl ⟨e,b.le⟩))
  exact ⟨1-u,by linarith,by linarith,by rw [g.rule];unfold arc at *;linarith⟩

theorem subdivide (gs : List Form) (R : V → V → Prop)
    (join : ∀ p q u, 0≤u → u≤1 → R p (mix p q u) → R (mix p q u) q → R p q)
    (localR : ∀ p q, stable gs p q → R p q) : ∀ p q, R p q := by
  induction gs generalizing R with
  | nil => exact fun p q => localR p q (by simp [stable])
  | cons g gs ih =>
    have step : ∀ p q, steady g p q → R p q := by
      apply ih (fun p q => steady g p q → R p q)
      · intro p q u l r a b h
        have v := h.split l r
        exact join p q u l r (a v.1) (b v.2)
      intro p q hs e
      apply localR
      intro i hi
      rcases List.mem_cons.mp hi with rfl|v
      · exact e
      exact hs i v
    intro p q
    by_cases h : steady g p q
    · exact step p q h
    obtain ⟨u,l,r,e⟩ := split_at h
    apply join p q u l r <;> apply step <;> unfold steady <;> rw [e] <;> simp [le_total]

def testEdge (a b : V) : Form := ⟨turn a b,turn_mix a b⟩
def forms (f : T) : List Form := [testEdge f.a f.b,testEdge f.b f.c,testEdge f.c f.a]
def pair (p : V) := loc p.z p.x
def revForm (g : Form) : Form := ⟨fun p => g.ev (pair p),fun p q u => g.rule (pair p) (pair q) u⟩
def diag : Form := ⟨fun p => p.x-p.z,by intros;simp only [mix,loc,arc];ring⟩
def cap : Form := ⟨fun p => 80-p.x-p.z,by intros;simp only [mix,loc,arc];ring⟩
def cuts (fs : List T) := diag::cap::(fs.flatMap forms ++ (fs.flatMap forms).map revForm)

theorem agree {fs : List T} {f : T} (hf : f∈fs) (h : stable (fs.flatMap forms) p q)
    (e : f.has (mix p q (1/2))) : f.has p ∧ f.has q := by
  have d (g : Form) (hg : g∈forms f) := h g (List.mem_flatMap.mpr ⟨f,hf,hg⟩)
  have a := (d (testEdge f.a f.b) (by simp [forms])).pass e.1
  have b := (d (testEdge f.b f.c) (by simp [forms])).pass e.2.1
  have c := (d (testEdge f.c f.a) (by simp [forms])).pass e.2.2
  exact ⟨⟨a.1,b.1,c.1⟩,a.2,b.2,c.2⟩

theorem mix_twice (p q : V) (l h u : ℚ) :
    mix (mix p q l) (mix p q h) u=mix p q (arc l h u) := by
  simp only [mix,loc,arc];congr 1 <;> ring
end E612.Odd.Cross.Strip.Mesh
