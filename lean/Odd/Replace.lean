import Odd.Profiles

/-! Adapt the independent layers and K_{d,d} replacement of Cambie and
Jooken (arXiv:2502.08626, pp. 2–3) to the potential test. Replacing one
layer by two gains one unit of length, saving p in the cutoff. The reverse
implication uses the exact-degree construction through Grouped.good_iff. -/
namespace E612.Odd.Replace
open Finset Erdos612
variable {W V k d p B r t : ℕ}

def pad (e : Fin W ↪ Fin V) (g : Fin V → Fin W) (a : State W d) : State V d :=
  (a.cells.map e, fun i j => a.2.1 (g i) (g j), fun i => a.2.2 (g i))

@[simp] theorem size_pad (e : Fin W ↪ Fin V) (g : Fin V → Fin W) (a : State W d) :
    (pad e g a).size = a.size := card_map _

theorem embed (e : Fin W ↪ Fin V) (g : Fin V → Fin W) (inv : Function.LeftInverse g e)
    {a b : State W d} (h : Step k a b) : Step k (pad e g a) (pad e g b) := by
  obtain ⟨X,ha,hb,out,inc,clq⟩ := h
  let Y : Mat V := fun i j => X (g i) (g j)
  have inside : ∀ (v : State W d) i j, (pad e g v).inner (e i) (e j) ↔ v.inner i j := by
    intro v i j
    simp [State.inner,pad,inv _,e.injective.eq_iff]
  have mapped : ∀ (v : State W d) s, (pad e g v).complete s →
      ∃ t, s = t.map e ∧ v.complete t := by
    intro v s hs
    have sub : s ⊆ v.cells.map e := hs.1
    obtain ⟨t,ht,ht'⟩ := subset_map_iff.mp sub
    subst s
    refine ⟨t,rfl,ht,?_⟩
    intro i hi j hj ne
    exact (inside v i j).mp (hs.2 _ (mem_map_of_mem e hi) _ (mem_map_of_mem e hj)
      (fun he => ne (e.injective he)))
  refine ⟨Y,by simpa,by simpa,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (show i ∈ a.cells.map e from hi)
    have h₁ : (pad e g a).back (e j) = a.back j := by simp [State.back,pad,inv _]
    have h₂ : (pad e g a).inside (e j) = (a.inside j).map e := by
      change (a.cells.map e).filter _ = _
      rw [filter_map]
      congr 1
      ext x; simp [State.inside,inside]
    have h₃ : (pad e g b).outgoing Y (e j) = (b.outgoing X j).map e := by
      simp only [State.outgoing,pad,State.cells,filter_map,Function.comp_def,Y,inv _]
    rw [h₁,h₂,h₃,card_map,card_map]; exact out j hj
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (show i ∈ b.cells.map e from hi)
    have h₁ : (pad e g b).back (e j) = b.back j := by simp [State.back,pad,inv _]
    have h₂ : (pad e g a).incoming Y (e j) = (a.incoming X j).map e := by
      simp only [State.incoming,pad,State.cells,filter_map,Function.comp_def,Y,inv _]
    rw [h₁,h₂,card_map]; exact inc j hj
  · intro s t hs ht hh
    obtain ⟨s',rfl,h₁⟩ := mapped _ _ hs
    obtain ⟨t',rfl,h₂⟩ := mapped _ _ ht
    rw [card_map,card_map]
    refine clq _ _ h₁ h₂ ?_
    intro i hi j hj
    simpa only [Y,inv _] using hh _ (mem_map_of_mem e hi) _ (mem_map_of_mem e hj)

theorem restrict (hw : 0 < W) (hi : W ≤ V) (ok : Grouped.Good V d k p B) :
    Grouped.Good W d k p B := by
  let : Nonempty (Fin W) := ⟨⟨0,hw⟩⟩
  let e : Fin W ↪ Fin V := ⟨Fin.castLE hi,fun _ _ h => Fin.ext (congrArg (fun i : Fin V => i.val) h)⟩
  obtain ⟨f,hf⟩ := ok
  refine ⟨fun x => f (pad e (Function.invFun e) x),?_⟩
  intro a b h
  simpa only [size_pad] using hf _ _ (embed e _ (Function.leftInverse_invFun e.injective) h)

/-- Remove edges inside a layer touching a replacement. To the right
of a large layer every cell can credit d incoming neighbours. To the
left there is no incoming requirement. -/
theorem change_left {a b : State W d} (h : Step k a b) : Step k (hub a.cells d) b := by
  obtain ⟨X,ha,hb,_,inc,clq⟩ := h
  refine ⟨X,ha,hb,?_,inc,?_⟩
  · intro i _
    change d ≤ d+_+_
    omega
  · intro s t hs ht hh
    have one := blank_small hs
    exact clq _ _ ⟨hs.1,by
      intro i hi j hj ne
      exact (ne (card_le_one.mp one i hi j hj)).elim⟩ ht hh

theorem change_right {a b : State W d} (h : Step k a b) :
    Step k a (blank b.cells (0 : Fin (d+1))) := by
  obtain ⟨X,ha,hb,out,inc,clq⟩ := h
  refine ⟨X,ha,hb,out,?_,?_⟩
  · exact fun j hj => ⟨(inc j hj).1,Nat.zero_le _⟩
  · intro s t hs ht hh
    have one := blank_small ht
    exact clq _ _ hs ⟨ht.1,by
      intro i hi j hj ne
      exact (ne (card_le_one.mp one i hi j hj)).elim⟩ hh

theorem both {a b : State W d} (h : Step k a b) (l r : Prop)
    [Decidable l] [Decidable r] :
    Step k (if l then hub a.cells d else a)
      (if r then blank b.cells (0 : Fin (d+1)) else b) := by
  split_ifs
  · exact change_right (change_left h)
  · exact change_left h
  · exact change_right h
  · exact h

variable {α : Type} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

set_option maxHeartbeats 1400000 in
theorem count (hc : G.Connected) (hcl : G.CliqueFree (k+1)) (hδ : G.minDegree = d)
    (hk : 2 ≤ k) (hd : 0 < d) (hw : d ≤ W) (cut : 2*d ≤ W+1+p)
    (ok : Grouped.Good W d k p B) :
    p*G.diam ≤ Fintype.card α + B := by
  obtain ⟨x,y,w,hw',hgeo⟩ := exists_diametral_walk G hc
  let S := bfsLayer G x
  choose s f hsf using (fun i => label x (S i) W)
  let a := fun i => encode G (s i) (f i) (bfsPrevLayer G x i) d
  have pos : ∀ i ≤ G.diam, (S i).Nonempty :=
    fun _ hi => bfsLayer_nonempty_of_diametral w hw' hgeo hi
  have size : ∀ i, (S i).card ≤ W → (a i).size = (S i).card := by
    intro i hi
    have hh := hsf i hi
    exact (card_image_iff.mpr hh.2).symm.trans (congrArg Finset.card hh.1)
  obtain ⟨z,_,hz⟩ := exists_subset_card_eq
    (s:=(univ : Finset (Fin W))) (n:=d) (by simpa using hw)
  let zero := (0 : Fin (d+1))
  let L := blank z zero
  let R := hub z d
  have Lsize : L.size = d := hz
  have Rsize : R.size = d := hz
  have mid : Step k L R := ⟨_,full_link hk (by omega) (by omega)
    (by simp [hz]) (by simp [hz])⟩
  let A := fun i => if (S i).card ≤ W then
      if (S (i+1)).card ≤ W then
        if (S (i-1)).card ≤ W then a i else hub (a i).cells d
      else blank (a i).cells zero
    else L
  obtain ⟨φ,hφ⟩ := ok
  let q := fun i => (φ (A i)).val
  have link : ∀ i < G.diam, q i + p ≤ (S i).card + q (i+1) := by
    intro i hi
    by_cases cur : (S i).card ≤ W
    · have sz := size i cur
      have sc : (A i).size = (S i).card := by
        dsimp only [A]; rw [ite_eq_left cur]
        split_ifs <;> exact sz
      suffices Step k (A i) (A (i+1)) by
        have h := hφ _ _ this
        rwa [sc] at h
      dsimp only [A]
      rw [ite_eq_left cur,Nat.add_sub_cancel,ite_eq_left cur]
      by_cases ne : (S (i+1)).card ≤ W
      · rw [ite_eq_left ne,ite_eq_left ne]
        have e : Step k (a i) (a (i+1)) := code_step G x i hc hcl hδ
          (hsf i cur) (hsf (i+1) ne) (pos i hi.le) (pos _ hi)
        simpa only [ite_not] using both e (¬ (S (i-1)).card ≤ W) (¬ (S (i+1+1)).card ≤ W)
      · rw [ite_eq_right ne,ite_eq_right ne]
        have hz' : 0 < (a i).cells.card := (card_pos.mpr (pos i hi.le)).trans_eq sz.symm
        exact ⟨_,full_link hk hz' (by omega) (by simp [hz]) (by simp [zero])⟩
    · have bridge : Step k R (A (i+1)) := by
        dsimp only [A]; rw [Nat.add_sub_cancel,ite_eq_right cur]
        by_cases ne : (S (i+1)).card ≤ W
        · rw [ite_eq_left ne]
          have hz' : 0 < (a (i+1)).cells.card :=
            (card_pos.mpr (pos _ hi)).trans_eq (size _ ne).symm
          split
          · exact ⟨_,full_link hk (by omega) hz' (by simp) (by simp [hz])⟩
          · exact ⟨_,full_link hk (by omega) hz' (by simp) (by simp [zero])⟩
        · rw [ite_eq_right ne]
          exact ⟨_,full_link hk (by omega) (by omega) (by simp) (by simp [zero])⟩
      have e := hφ _ _ mid
      have h := hφ _ _ bridge
      have eq : q i = (φ L).val := by simp only [q,A,ite_eq_right cur]
      change q i + p ≤ (S i).card + (φ (A (i+1))).val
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
  have tot : (∑ i ∈ range (G.diam+1), (S i).card) = Fintype.card α :=
    sum_bfsLayer_card hc x
  rw [sum_range_succ] at tot
  have := all G.diam le_rfl
  have : q G.diam < B+1 := (φ (A G.diam)).isLt
  omega

def limit (r t : ℕ) := 2*(t*(3*r-1)) - r*t - 1

theorem bounds (hr : 2 ≤ r) (ht : 0 < t) :
    let d := t*(3*r-1)
    d ≤ limit r t ∧ limit r t + 1 + r*t = 2*d ∧ limit r t < Grouped.span r t := by
  intro d
  have h₀ := Nat.mul_le_mul_right t hr
  have h₁ : r*t+t ≤ d := by
    rw [← Nat.succ_mul,Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨hg,_,eq,_,_⟩ := Grouped.dimensions hr ht
  have h₂ := Nat.le_mul_of_pos_left d hg
  change Grouped.span r t = 2*(Grouped.bins r t*d) at eq
  change d ≤ 2*d-r*t-1 ∧ 2*d-r*t-1+1+r*t=2*d ∧ 2*d-r*t-1 < Grouped.span r t
  omega

def evaluate (r t : ℕ) :=
  Relax.evaluate (A:=Profile.Code (limit r t) (t*(3*r-1))) (Profile.arc (2*r))
    (fun a => (Profile.decode a).size) (r*t) (Grouped.height r t)

theorem exact_iff (hr : 2 ≤ r) (ht : 0 < t) :
    Claim r (t*(3*r-1)) ↔ evaluate r t = true := by
  let d := t*(3*r-1)
  have hd : 0 < d := Nat.mul_pos ht (by omega)
  have hp : (0:ℝ) < ↑(r*t:ℕ) := by exact_mod_cast (Nat.mul_pos (by omega : 0 < r) ht)
  obtain ⟨hw,cut,hspan⟩ := bounds hr ht
  rw [evaluate,Relax.evaluate_iff,← Profile.reduction hd]
  constructor
  · intro h
    exact restrict (hd.trans_le hw) hspan.le ((Grouped.good_iff hr ht).mp h)
  · intro h
    refine ⟨(Grouped.height r t:ℝ)/↑(r*t:ℕ),?_⟩
    intro V _ H _ hc hcl hδ
    classical
    rw [factor hr ht,← add_div,le_div_iff₀ hp,mul_comm]
    exact_mod_cast count H hc hcl hδ (by omega) hd hw cut.ge h

theorem equivalent (hr : 2 ≤ r) (ht : 0 < t) : evaluate r t = relax r t := by
  apply Bool.eq_iff_iff.mpr
  rw [← exact_iff hr ht,← relax_iff hr ht]

end E612.Odd.Replace
