import Odd.GullyWords

/-! A row dictionary may reuse extrema across different positions, rows
and even slopes if the adjusted first differences agree. A record is
relative to the price at the first column. The terminal displacement
is also needed when the next record is attached. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open Finset
set_option maxHeartbeats 3200000

structure Trace where
  delta : ℚ
  low : ℚ
  high : ℚ

namespace Trace
def single (d : ℚ) : Trace := ⟨d,min 0 d,max 0 d⟩
def join (r s : Trace) : Trace :=
  ⟨r.delta+s.delta,min r.low (r.delta+s.low),max r.high (r.delta+s.high)⟩

/-- n increments cover n+1 columns. Consecutive records share one column. -/
structure Valid (f : ℕ → ℚ) (n : ℕ) (r : Trace) : Prop where
  last : f n-f 0 = r.delta
  bounds : ∀ i, i≤n → r.low ≤ f i-f 0 ∧ f i-f 0 ≤ r.high
  bottom : ∃ i, i≤n ∧ f i-f 0=r.low
  top : ∃ i, i≤n ∧ f i-f 0=r.high

variable {f g : ℕ → ℚ} {n k : ℕ} {r s : Trace}

theorem point (f : ℕ → ℚ) : Valid f 0 ⟨0,0,0⟩ := by
  constructor
  · simp
  · intro i hi; simp [show i=0 by omega]
  · exact ⟨0,le_rfl,sub_self _⟩
  exact ⟨0,le_rfl,sub_self _⟩

theorem step (f : ℕ → ℚ) : Valid f 1 (single (f 1-f 0)) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i h
    interval_cases i <;> simp [single]
  · rcases le_total 0 (f 1-f 0) with h|h
    · exact ⟨0,by decide,by simp [single,min_eq_left h]⟩
    exact ⟨1,le_rfl,(min_eq_right h).symm⟩
  rcases le_total 0 (f 1-f 0) with h|h
  · exact ⟨1,le_rfl,(max_eq_right h).symm⟩
  exact ⟨0,by decide,by simp [single,max_eq_left h]⟩

theorem Valid.join (a : Valid f n r) (b : Valid (fun i => f (n+i)) k s) :
    Valid f (n+k) (r.join s) := by
  have h (i : ℕ) : f (n+i)-f 0=r.delta+(f (n+i)-f (n+0)) := by
    simp only [Nat.add_zero];linarith only [a.last]
  constructor
  · rw [h,b.last];rfl
  · intro i hi
    rcases le_total i n with e|e
    · exact ⟨(min_le_left _ _).trans (a.bounds i e).1,
        (a.bounds i e).2.trans (le_max_left _ _)⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
    have v := b.bounds j (by omega)
    rw [h]
    exact ⟨(min_le_right _ _).trans (add_le_add_right v.1 _),
      (add_le_add_right v.2 _).trans (le_max_right _ _)⟩
  · rcases le_total r.low (r.delta+s.low) with o|o
    · obtain ⟨i,e,t⟩ := a.bottom
      exact ⟨i,by omega,t.trans (min_eq_left o).symm⟩
    obtain ⟨j,e,t⟩ := b.bottom
    exact ⟨n+j,by omega,by rw [h,t];exact (min_eq_right o).symm⟩
  rcases le_total r.high (r.delta+s.high) with o|o
  · obtain ⟨j,e,t⟩ := b.top
    exact ⟨n+j,by omega,by rw [h,t];exact (max_eq_right o).symm⟩
  obtain ⟨i,e,t⟩ := a.top
  exact ⟨i,by omega,t.trans (max_eq_left o).symm⟩

theorem Valid.reuse (a : Valid f n r)
    (e : ∀ i, i<n → f (i+1)-f i=g (i+1)-g i) : Valid g n r := by
  have same (i : ℕ) (hi : i≤n) : g i-g 0=f i-f 0 := by
    induction i with
    | zero => simp
    | succ i ih => linarith only [ih (by omega),e i hi]
  refine ⟨(same n le_rfl).trans a.last,fun i hi => ?_,?_,?_⟩
  · rw [same i hi];exact a.bounds i hi
  · obtain ⟨i,h,t⟩ := a.bottom
    exact ⟨i,h,(same i h).trans t⟩
  obtain ⟨i,h,t⟩ := a.top
  exact ⟨i,h,(same i h).trans t⟩

variable {l h : ℕ}

theorem extrema (e : l≤h) (t : Valid (fun i => f (l+i)) (h-l) r) :
    (Icc l h).sup' (nonempty_Icc.mpr e) f = f l+r.high ∧
    (Icc l h).inf' (nonempty_Icc.mpr e) f = f l+r.low := by
  have b (x) (hx : x∈Icc l h) : f l+r.low≤f x ∧ f x≤f l+r.high := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    have v := t.bounds (x-l) (by omega)
    simp only [Nat.add_zero,Nat.add_sub_of_le lo] at v
    constructor <;> linarith only [v.1,v.2]
  constructor
  · apply le_antisymm (sup'_le _ _ (fun x hx => (b x hx).2))
    obtain ⟨i,hi,ti⟩ := t.top
    have m : l+i∈Icc l h := mem_Icc.mpr (by omega)
    simp only [Nat.add_zero] at ti
    exact le_trans (by linarith only [ti]) (le_sup' f m)
  apply le_antisymm _ (le_inf' _ _ (fun x hx => (b x hx).1))
  obtain ⟨i,hi,ti⟩ := t.bottom
  have m : l+i∈Icc l h := mem_Icc.mpr (by omega)
  simp only [Nat.add_zero] at ti
  exact le_trans (inf'_le f m) (by linarith only [ti])

theorem tilt_iff {G : ℕ → ℕ → ℚ} {p q w z : ℕ} {m c : ℚ} (e : l≤h)
    (a : Valid (fun i => src G p q z (l+i) - c*((l+i:ℕ):ℚ)) (h-l) r)
    (b : Valid (fun i => dst G w q z (l+i) - c*((l+i:ℕ):ℚ)) (h-l) s) :
    Tilt G p q w z l h m c ↔ changeAt G p q w l z+s.high-r.low ≤ m := by
  have u := (extrema (f:=fun x => src G p q z x-c*x) e a).2
  have v := (extrema (f:=fun x => dst G w q z x-c*x) e b).1
  change _ ↔ dst G w q z l-src G p q z l+s.high-r.low ≤ m
  constructor
  · intro t
    have j := t e
    rw [u,v] at j
    linarith only [j]
  intro j d
  rw [u,v]
  linarith only [j]

end Trace
end E612.Odd.Cross.Strip.Slab.Gully
