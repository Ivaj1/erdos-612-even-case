import Odd.Iteration
import Odd.Exact

/-! Smaller exact search. Split a small boundary into groups of at most
k-1 vertices. Each group can share d independent neighbours. Two such
independent layers may be placed directly next to one another. -/
namespace E612.Odd.Grouped
open Finset
variable {W d k p g : ℕ}

theorem groups (s : Finset (Fin W)) (h : s.card ≤ g*(k-1)) (hg : g ≤ W) :
    ∃ f : Fin W → Fin W, (s.image f).card ≤ g ∧
      ∀ u ⊆ s, ∀ z, (∀ i ∈ u, f i = z) → u.card ≤ k-1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=↥s) (β:=Fin g × Fin (k-1))
    (by simpa using h)
  let π : Fin g → Fin W := Fin.castLE hg
  have inj : Function.Injective π := fun x y h => Fin.ext (congrArg (fun v : Fin W => v.val) h)
  let f := fun i => if hi : i ∈ s then π (e ⟨i,hi⟩).1 else i
  have val : ∀ x : ↥s, f x.val = π (e x).1 := fun x => by simp [f,x.property]
  have sub : s.image f ⊆ univ.image π := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨_,mem_univ _,(val ⟨i,hi⟩).symm⟩
  refine ⟨f,(card_le_card sub).trans (card_image_le.trans (by simp)),?_⟩
  intro u hu z H
  let j := fun i : ↥u => (e ⟨i.val,hu i.property⟩).2
  have hj : Function.Injective j := by
    intro i i' eq
    have he : (e ⟨i.val,hu i.property⟩).1 = (e ⟨i'.val,hu i'.property⟩).1 := by
      apply inj
      rw [← val,← val,H _ i.property,H _ i'.property]
    exact Subtype.ext (congrArg (fun v : ↥s => v.val) (e.injective (Prod.ext he eq)))
  simpa using Fintype.card_le_of_injective _ hj

theorem bridge (a : State W d)
    (hk : 2 ≤ k) (hd : 0 < d) (ha : 0 < a.size)
    (hg : a.size ≤ g*(k-1)) (hw : g*d ≤ W) (hfree : ∀ u, a.complete u → u.card ≤ k) :
    ∃ z : Finset (Fin W), d ≤ z.card ∧ z.card ≤ g*d ∧
      Step k (hub z d) a ∧ Step k a (blank z (0 : Fin (d+1))) := by
  obtain ⟨f,hf,hsmall⟩ := groups a.cells hg ((Nat.le_mul_of_pos_right _ hd).trans hw)
  have hs : 0 < (a.cells.image f).card := card_pos.mpr ((card_pos.mp ha).image _)
  obtain ⟨z,π,hz,hπ,hb⟩ := private_cells _ hd hs ((Nat.mul_le_mul_right _ hf).trans hw)
  have hdz : d ≤ z.card := by rw [hz]; exact Nat.le_mul_of_pos_left _ hs
  let Y : Mat W := fun i j => decide (π i = f j)
  let Z : Mat W := fun i j => Y j i
  refine ⟨z,hdz,hz.trans_le (Nat.mul_le_mul_right _ hf),⟨Y,?_⟩,⟨Z,?_⟩⟩
  · refine ⟨hd.trans_le hdz,ha,?_,?_,?_⟩
    · intro i _
      change d ≤ d + _ + _
      omega
    · intro j hj
      have h : d ≤ ((hub z d).incoming Y j).card := by
        simpa [State.incoming,State.cells,hub,blank,Y] using hb (f j) (mem_image_of_mem _ hj)
      exact ⟨hd.trans_le h,(Nat.le_of_lt_succ (a.2.2 j).isLt).trans h⟩
    · intro u v hu hv hall
      rcases u.eq_empty_or_nonempty with e|⟨i,hi⟩
      · simpa [e] using hfree v hv
      · have cv := hsmall v hv.1 (π i) (fun j hj => (of_decide_eq_true (hall i hi j hj)).symm)
        have := blank_small hu
        omega
  · refine ⟨ha,hd.trans_le hdz,?_,?_,?_⟩
    · intro i hi
      have h : d ≤ ((blank z (0 : Fin (d+1))).outgoing Z i).card := by
        simpa [State.outgoing,State.cells,blank,Z,Y] using hb (f i) (mem_image_of_mem _ hi)
      omega
    · intro j hj
      obtain ⟨i,hi,he⟩ := mem_image.mp (hπ j hj)
      exact ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by simp [Z,Y,he]⟩⟩,Nat.zero_le _⟩
    · intro u v hu hv hall
      rcases v.eq_empty_or_nonempty with e|⟨j,hj⟩
      · simpa [e] using hfree u hu
      · have cu := hsmall u hu.1 (π j) (fun i hi => (of_decide_eq_true (hall i hi j hj)).symm)
        have := blank_small hv
        omega

/-- The exterior hub is needed only once, outside the repeated circuit. -/
theorem ring_bound (s z : Finset (Fin W)) (hs : s.card = d)
    (hd : 0 < d) (hk : 2 ≤ k) (hz : d ≤ z.card)
    (cycle : ∀ l n, Path k (hub s d) (hub s d) l n → p*l ≤ n)
    {l n : ℕ} (u : Path k (hub z d) (hub z d) l n) : p*l ≤ n := by
  have e₁ : Step k (hub s d) (hub z d) :=
    ⟨_,full_link hk (by omega) (by omega) (by simp) (by simp [hs])⟩
  have e₂ : Step k (hub z d) (hub s d) :=
    ⟨_,full_link hk (by omega) (by omega) (by simp) (by simpa using hz)⟩
  let m := d+z.card+1
  have h := cycle _ _ (((Path.one e₁).join (u.power m)).join (Path.one e₂))
  simp only [hub,blank_size,hs] at h
  by_contra! bad
  have h₂ : m*n+m ≤ p*(m*l) := by
    rw [← Nat.mul_succ,mul_left_comm]
    exact Nat.mul_le_mul_left m bad
  rw [Nat.mul_add,Nat.mul_add] at h
  unfold m at *
  omega

def cap (g d p : ℕ) := 2*(g*d)-2*p

theorem path_bound (s : Finset (Fin W)) (hs : s.card = d)
    (hd : 0 < d) (hk : 2 ≤ k) (hw : g*d ≤ W) (hg : p-1 ≤ g*(k-1))
    (cycle : ∀ l n, Path k (hub s d) (hub s d) l n → p*l ≤ n)
    {a b : State W d} {l n : ℕ} (u : Path k a b l n) :
    p*l ≤ n + cap g d p := by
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
    obtain ⟨X,hX⟩ := edge
    obtain ⟨Y,hY⟩ := last
    obtain ⟨s₁,lo₁,hi₁,e₁,_⟩ := bridge a hk hd hX.1 (by omega : a.size ≤ g*(k-1)) hw
      (fun v hv => by simpa using hX.2.2.2.2 v ∅ hv (State.empty _) (by simp))
    obtain ⟨s₂,lo₂,hi₂,_,e₂⟩ := bridge z hk hd hY.1 (by omega : z.size ≤ g*(k-1)) hw
      (fun v hv => by simpa using hY.2.2.2.2 v ∅ hv (State.empty _) (by simp))
    have e₃ : Step k (blank s₂ (0 : Fin (d+1))) (hub s₁ d) :=
      ⟨_,full_link hk (by omega) (by omega) (by simpa using lo₁) (by simpa using lo₂)⟩
    have H := ring_bound s s₁ hs hd hk lo₁ cycle
      ((Path.one e₁).join (pre.join (.cons e₂ (.one e₃))))
    simp only [hub,blank_size,Nat.mul_add,Nat.mul_one] at H
    unfold cap
    rw [Nat.mul_succ]
    omega


def Good (W d k p B : ℕ) :=
  ∃ f : State W d → Fin (B+1), ∀ a b, Step k a b → (f a).val + p ≤ a.size + (f b).val

variable {B : ℕ}
theorem potential
    (bound : ∀ {a b : State W d} {l n}, Path k a b l n → p*l ≤ n + B) :
    Good W d k p B := by
  classical
  let q := fun b : State W d =>
    (range (B + 1)).filter (fun v => ∃ a l n, Path k a b l n ∧ n+v = p*l)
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

open Erdos612
variable {r t : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem count_bound (hc : G.Connected) (hcl : G.CliqueFree (k+1)) (hδ : G.minDegree = d)
    (pass : Good (B+2*p) d k p B) :
    p*G.diam ≤ Fintype.card V + (B + p) := by
  obtain ⟨x,y,w,hw,hgeo⟩ := exists_diametral_walk G hc
  let S := bfsLayer G x
  choose s f hsf using (fun i => label x (S i) (B+2*p))
  let a := fun i => encode G (s i) (f i) (bfsPrevLayer G x i) d
  have pos : ∀ i ≤ G.diam, (S i).Nonempty :=
    fun _ hi => bfsLayer_nonempty_of_diametral w hw hgeo hi
  have sz : ∀ i, (S i).card ≤ B+2*p → (a i).size = (S i).card := by
    intro i hi
    have hh := hsf i hi
    exact (card_image_iff.mpr hh.2).symm.trans (congrArg Finset.card hh.1)
  obtain ⟨φ,hφ⟩ := pass
  let q := fun i => if (S i).card ≤ B+2*p then (φ (a i)).val else B + p
  have cap : ∀ i, q i ≤ B + p := by
    intro i
    have := (φ (a i)).isLt
    dsimp only [q]
    split <;> omega
  have link : ∀ i < G.diam, q i + p ≤ (S i).card + q (i+1) := by
    intro i hi
    by_cases hi' : (S i).card ≤ B+2*p
    · dsimp only [q]
      rw [ite_eq_left hi']
      split
      next hj =>
        have link : Step k (a i) (a (i+1)) :=
          code_step G x i hc hcl hδ (hsf i hi') (hsf (i+1) hj) (pos i hi.le) (pos _ hi)
        have b := hφ _ _ link
        rwa [sz i hi'] at b
      next =>
        have := (φ (a i)).isLt
        omega
    · have := cap i
      omega
  have all : ∀ j ≤ G.diam, p*j ≤ (∑ i ∈ range j, (S i).card) + q j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := link j hj
      rw [sum_range_succ,Nat.mul_succ]
      omega
  have tot : (∑ i ∈ range (G.diam+1), (S i).card) = Fintype.card V :=
    sum_bfsLayer_card hc x
  rw [sum_range_succ] at tot
  have := all G.diam le_rfl
  have := cap G.diam
  omega

theorem sufficient (hr : 2 ≤ r) (ht : 0 < t) (h : Good (B+2*(r*t)) (t*(3*r-1)) (2*r) (r*t) B) :
    Claim r (t*(3*r-1)) := by
  let p := r*t
  let B₁ := B + p
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p from Nat.mul_pos (by omega) ht)
  refine ⟨(B₁:ℝ)/p,?_⟩
  intro V _ H _ hc hcl hδ
  classical
  have bound : p*H.diam ≤ Fintype.card V + B₁ := count_bound H hc hcl hδ h
  rw [factor hr ht,← add_div,le_div_iff₀ hp,mul_comm]
  exact_mod_cast bound

def bins (r t : ℕ) := cd (r*t-1) (2*r-1)

def height (r t : ℕ) := cap (bins r t) (t*(3*r-1)) (r*t)

def span (r t : ℕ) := height r t + 2*(r*t)

theorem dimensions (hr : 2 ≤ r) (ht : 0 < t) :
    let d := t*(3*r-1)
    0 < bins r t ∧ bins r t ≤ t ∧
    span r t = 2*(bins r t*d) ∧ span r t ≤ 2*(t*d) ∧
    span r t < width d (r*t) := by
  intro d
  have lo : 2*t ≤ r*t := Nat.mul_le_mul_right _ hr
  have pos : 0 < bins r t := cd_pos _ _ (by omega) (by omega)
  have up : bins r t ≤ t := by
    have he := Nat.mul_le_mul_left t (by omega : r ≤ 2*r-1)
    rw [Nat.mul_comm t r] at he
    unfold bins cd
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul t (2*r-1)]; omega
  have h₁ : r*t ≤ d := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h₂ : d ≤ bins r t*d := Nat.le_mul_of_pos_left _ pos
  have h₃ := Nat.mul_le_mul_right d up
  have h₄ := Nat.mul_le_mul_right d (by omega : t ≤ r*t)
  have eq : span r t = 2*(bins r t*d) := by
    change 2*(bins r t*d)-2*(r*t)+2*(r*t) = _
    omega
  unfold width budget
  exact ⟨pos,up,eq,by omega,by omega⟩

theorem good_iff (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ Good (span r t) (t*(3*r-1)) (2*r) (r*t) (height r t) := by
  refine ⟨?_,sufficient hr ht⟩
  intro claim
  obtain ⟨hg,_,e,_,_⟩ := dimensions hr ht
  let d := t*(3*r-1)
  have hd : 0 < d := Nat.mul_pos ht (by omega)
  have hw : bins r t*d ≤ span r t := by rw [e]; unfold d; omega
  have bound : d ≤ span r t := (Nat.le_mul_of_pos_left d hg).trans hw
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin (span r t)))) (n := d) (by simpa using bound)
  apply potential
  intro a b l n u
  exact path_bound s hs hd (by omega) hw (cd_le _ _ (by omega))
    (fun _ _ v => hub_bound hr ht claim s hs v) u

def evaluate (r t : ℕ) := Relax.evaluate (A:=State (span r t) (t*(3*r-1)))
  (Step (2*r)) State.size (r*t) (height r t)

theorem exact_iff (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ evaluate r t = true := by
  rw [good_iff hr ht,evaluate,Relax.evaluate_iff]
  rfl

end E612.Odd.Grouped
