import Odd.Caps

/-! A uniform diameter bound prevents profitable closed walks.
Conversely any excessive gain can be closed up at bounded cost. -/
namespace E612.Odd
open Finset
variable {W d k r t p : ℕ}

theorem no_loss (hr : 2 ≤ r) (ht : 0 < t) (claim : Claim r (t*(3*r-1)))
    (l n b : ℕ)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), G.Connected ∧ G.CliqueFree (2*r+1) ∧
      G.minDegree = t*(3*r-1) ∧ m*l ≤ G.diam ∧ Fintype.card V ≤ m*n+b) :
    r*t*l ≤ n := by
  obtain ⟨C,hC⟩ := claim
  let p := r*t
  have pp : 0 < p := Nat.mul_pos (by omega) ht
  have hp : (0:ℝ) < p := by exact_mod_cast pp
  obtain ⟨m,hm⟩ := exists_nat_gt ((b:ℝ) + |C| * p)
  have hm' : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  obtain ⟨V,f,G,g,conn,clq,hδ,hD,hN⟩ := h m (by exact_mod_cast hm')
  have bound := hC V G conn clq hδ
  rw [factor hr ht, ← sub_le_iff_le_add, le_div_iff₀ hp] at bound
  by_contra! hlt
  have hprod : m*n+m ≤ G.diam*p := by
    rw [← Nat.mul_succ]
    have hstep : n+1 ≤ l*p := by rw [Nat.mul_comm l]; exact hlt
    exact (Nat.mul_le_mul_left m hstep).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right p hD)
  have hpr : (m:ℝ)*n+m ≤ G.diam*p := by exact_mod_cast hprod
  have hca : (Fintype.card V:ℝ) ≤ (m:ℝ)*n+b := by exact_mod_cast hN
  linarith [mul_le_mul_of_nonneg_right (le_abs_self C) hp.le]

def prepend {α : Type} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => f i

theorem capped_path (hd : 0 < d) (hk : 2 ≤ k) (s : Finset (Fin W)) (hs : s.card = d)
    {l n : ℕ} (u : Path k (hub s d) (hub s d) l n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.CliqueFree (k+1) ∧ G.minDegree = d ∧ l ≤ G.diam ∧
      Fintype.card V ≤ n+(2*d+1) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨A,Y,h0,hl,hA,hN⟩ := u.unpack
  let F := prepend (blank {x} (0 : Fin (d+1))) (prepend (blank s 0) A)
  let X := prepend (allEdges W) (prepend (allEdges W) Y)
  have hlast : F (l+2) = hub s d := hl
  have hlink : ∀ i < l+2, Link k (F i) (F (i+1)) (X i) := by
    rintro (_|_|i) hi
    · exact full_link hk (by simp) (by omega) (by simp [hs]) (by simp)
    · change Link k (blank s (0 : Fin (d+1))) (A 0) (allEdges W)
      rw [h0]; exact full_link hk (by omega) (by omega) (by simp [hs]) (by simp [hs])
    · exact hA i (by omega)
  have hf : (F 0).size = 1 := card_singleton _
  have hh : (F 1).size = d := hs
  obtain ⟨hc,hk',hδ,hdiam⟩ := realize F X (l+2) (by omega) hlink
    (by intro i _; rfl) hf hh (by rw [hlast]; intro i _; exact le_rfl)
  refine ⟨Vertex F (l+2),inferInstance,graph F X (l+2),inferInstance,hc,hk',hδ,by omega,?_⟩
  rw [order,sum_range_succ _ (l+2),sum_range_succ',sum_range_succ',hf,hh,hlast,hub,blank_size,hs]
  change (∑ i ∈ range l, (A i).size) + d + 1 + d ≤ _
  omega

theorem hub_bound (hr : 2 ≤ r) (ht : 0 < t) (claim : Claim r (t*(3*r-1)))
    (s : Finset (Fin W)) (hs : s.card = t*(3*r-1))
    {l n : ℕ} (u : Path (2*r) (hub s (t*(3*r-1))) (hub s (t*(3*r-1))) l n) :
    r*t*l ≤ n := by
  apply no_loss hr ht claim l n (2*(t*(3*r-1))+1)
  intro m _
  exact capped_path (Nat.mul_pos ht (by omega)) (by omega) s hs (u.power m)

theorem path_bound (s : Finset (Fin W)) (hs : s.card = d)
    (hd : 0 < d) (hk : 2 ≤ k) (hw : p*d ≤ W)
    (cycle : ∀ l n, Path k (hub s d) (hub s d) l n → p*l ≤ n)
    {a b : State W d} {l n : ℕ} (u : Path k a b l n) :
    p*l ≤ n + budget d p := by
  induction l generalizing a b n with
  | zero => simp
  | succ l ih =>
    obtain ⟨c,x,edge,tail,eq⟩ : ∃ c x, Step k a c ∧ Path k c b l x ∧ n = a.size+x := by
      cases u with
      | cons e h => exact ⟨_,_,e,h,rfl⟩
    by_cases ha : p ≤ a.size
    · have := ih tail; rw [Nat.mul_succ]; omega
    obtain hnil | ⟨z,i,y,pre,last,hei,hen⟩ := u.last
    · omega
    have hi : i = l := by omega
    subst i
    by_cases hz : p ≤ z.size
    · have := ih pre; rw [Nat.mul_succ]; omega
    have conn : ∀ v w : State W d, Step k v w → ¬ p ≤ v.size →
        Path k (hub s d) v 2 (d+v.size*d) ∧ Path k v (hub s d) 2 (v.size+v.size*d) := by
      rintro v w ⟨X,h⟩ hsmall
      apply bridges s v hk hs hd h.1 ((Nat.mul_le_mul_right _ (by omega : v.size ≤ p)).trans hw)
      intro group hg
      simpa using h.2.2.2.2 group ∅ hg (State.empty _) (by simp)
    have q := ((conn _ _ edge ha).1.join pre).join (conn _ _ last hz).2
    have hq := cycle _ _ q
    have h₁ := Nat.mul_le_mul_right d (le_of_not_ge ha)
    have h₂ := Nat.mul_le_mul_right d (le_of_not_ge hz)
    have h₃ := Nat.mul_le_mul_left p (show l+1 ≤ 2+l+2 by omega)
    unfold budget
    omega

theorem potential
    (bound : ∀ {a b : State (width d p) d} {l n}, Path k a b l n → p*l ≤ n + budget d p) :
    Pass k d p := by
  classical
  let q := fun b : State (width d p) d =>
    (range (budget d p + 1)).filter (fun v => ∃ a l n, Path k a b l n ∧ n+v = p*l)
  have ne : ∀ b, (q b).Nonempty :=
    fun b => ⟨0,mem_filter.mpr ⟨by simp, b,0,0,Path.nil b,by simp⟩⟩
  let f := fun b => (q b).max' (ne b)
  have mem : ∀ b, f b ∈ q b := fun b => max'_mem _ _
  refine ⟨fun b => ⟨f b, mem_range.mp (mem_filter.mp (mem b)).1⟩,?_⟩
  intro a b e
  change f a + p ≤ a.size + f b
  obtain ⟨z,l,n,u,eq⟩ := (mem_filter.mp (mem a)).2
  have v := u.join (Path.one e)
  have h := bound v
  rw [Nat.mul_succ] at h
  by_cases h' : f a + p ≤ a.size
  · omega
  have hmem : f a + p - a.size ∈ q b := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),z,_,_,v,?_⟩
    rw [Nat.mul_succ]; omega
  have : f a + p - a.size ≤ f b := le_max' _ _ hmem
  omega

theorem necessary (hr : 2 ≤ r) (ht : 0 < t) (h : Claim r (t*(3*r-1))) :
    Pass (2*r) (t*(3*r-1)) (r*t) := by
  let d := t*(3*r-1)
  let p := r*t
  have hd : 0 < d := Nat.mul_pos ht (by omega)
  have hw : d ≤ width d p := by unfold width budget; omega
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin (width d p)))) (n := d) (by simpa using hw)
  apply potential
  intro a b l n u
  exact path_bound s hs hd (by omega) (by change p*d ≤ width d p; unfold width budget; omega)
    (fun _ _ q => hub_bound hr ht h s hs q) u

end E612.Odd
