import StraitAffine
namespace E612.Strait
set_option maxHeartbeats 4400000
variable {α : Type} {M : Mix α} {P : α → Prop} {s : List (α → Rat)} {h : α → Rat}

theorem extendFace {x y : α} (p : Flat M P) (q : Linear M h)
    (sl : ∀ f ∈ s, Linear M f) (b : ∀ z, P z → Fits s z → h z ≤ 0)
    (a : P x) (c : P y) (d : Fits s y) (l : h x < h y) :
    ∃ z, P z ∧ Fits s z ∧ h y ≤ h z ∧ ∃ f ∈ s, f z=0 := by
  have v : ∃ f ∈ s, f y < f x := by
    by_cases v : ∃ f ∈ s, f y < f x
    · exact v
    let t := (1-h x)/(h y-h x)
    have tt : t*(h y-h x) = 1-h x := Rat.div_mul_cancel (by grind)
    have e : 1≤t := by
      by_cases e : 1≤t
      · exact e
      have := Rat.mul_pos (show 0<1-t by grind) (show 0<h y-h x by grind)
      have := b y c d
      grind
    have r : Fits s (M x y t) := by
      intro f g
      rw [sl f g]
      have := Rat.mul_nonneg (show 0≤t-1 by grind) (show 0≤f y-f x by grind)
      have := d f g
      grind
    have u := b _ (p x y t a c) r
    rw [q] at u;grind
  let root : (α → Rat) → Rat := fun f => f x / (f x-f y)
  obtain ⟨f,⟨hf,lt⟩,small⟩ := finiteBest s (fun f => -root f) (fun f => f y < f x) v
  obtain ⟨t,r⟩ := through (f x) (f y) lt (d f hf)
  change 1≤root f at t
  change f x+root f*(f y-f x)=0 at r
  refine ⟨M x y (root f),p _ _ _ a c,?_,?_,f,hf,?_⟩
  · intro j g
    rw [sl j g]
    have := d j g
    by_cases o : j y < j x
    · have le := small j ⟨g,o⟩
      have z := (through _ _ o (d j g)).2
      change j x+root j*(j y-j x)=0 at z
      have := Rat.mul_nonneg (show 0≤root j-root f by grind) (show 0≤j x-j y by grind)
      grind
    have := Rat.mul_nonneg (show 0≤root f-1 by grind) (show 0≤j y-j x by grind)
    grind
  · rw [q];have := Rat.mul_nonneg (show 0≤root f-1 by grind) (show 0≤h y-h x by grind);grind
  rw [sl f hf,r]

theorem bestFlat (p : Flat M P) (q : Linear M h)
    (sl : ∀ f ∈ s, Linear M f) (b : ∀ z, P z → Fits s z → h z ≤ 0) :
    HasBest (fun x => P x ∧ Fits s x) h := by
  classical
  generalize eq : s.length = n
  induction n using Nat.strongRecOn generalizing P s with
  | ind n ih =>
    intro ex
    obtain ⟨x,px,fx⟩ := ex
    by_cases done : ∀ y, P y ∧ Fits s y → h y ≤ h x
    · exact ⟨x,⟨px,fx⟩,done⟩
    have up : ∃ y, P y ∧ Fits s y ∧ h x < h y := by grind
    let R := fun (f : α → Rat) (z : α) => (P z ∧ f z=0) ∧ Fits (s.erase f) z
    have merge {f : α → Rat} {z : α} (u : R f z) : P z ∧ Fits s z := by
      refine ⟨u.1.1,?_⟩
      intro g v
      by_cases l : g=f
      · rw [l,u.1.2];grind
      exact u.2 g ((List.mem_erase_of_ne (by exact l)).mpr v)
    have best : HasBest (fun z => ∃ f ∈ s, R f z) h := by
      apply union
      intro f g
      have len : (s.erase f).length < s.length := by
        rw [List.length_erase_of_mem g]
        have : s.length > 0 := List.length_pos_of_mem g
        omega
      exact ih (s.erase f).length (by omega) (s:=s.erase f) (zeroFlat p (sl f g)) (fun k a => sl k (List.mem_of_mem_erase a))
        (fun z e a => b z e.1 (merge (f:=f) ⟨e,a⟩).2) rfl
    have improve (y : α) (py : P y) (fy : Fits s y) (l : h x < h y) :
        ∃ z, (∃ f ∈ s, R f z) ∧ h y ≤ h z := by
      obtain ⟨z,pg,fg,hy,f,hf,ff⟩ := extendFace p q sl b px py fy l
      exact ⟨z,⟨f,hf,⟨pg,ff⟩,fun i v => fg i (List.mem_of_mem_erase v)⟩,hy⟩
    obtain ⟨y,py,fy,lt⟩ := up
    obtain ⟨z,pz,hz⟩ := improve y py fy lt
    obtain ⟨w,⟨f,_,rw⟩,great⟩ := best ⟨z,pz⟩
    refine ⟨w,merge rw,?_⟩
    rintro u ⟨pu,fu⟩
    by_cases t : h x < h u
    · obtain ⟨v,pv,lv⟩ := improve u pu fu t
      exact Rat.le_trans lv (great v pv)
    have := great z pz
    grind
end E612.Strait
