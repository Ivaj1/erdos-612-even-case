import Odd.LoopWalk

/-! Exact cap truncation for the relaxed pair graph. A profitable loop
in this graph alone does not give a counterexample to the graph claim. -/
namespace E612.Odd.Mirror
open Finset
set_option maxHeartbeats 2200000

def cutoff (p N : ℕ) := p*N+2*p

def window {α : Type} (E : α → α → Prop) (cost : α → ℕ) (L : ℕ) (v w : α) :=
  E v w ∧ cost v < L ∧ cost w < L

theorem extend {α : Type} {E : α → α → Prop} {cost : α → ℕ} {p : ℕ} {F : Finset α}
    (none : clear (window E cost (cutoff p F.card)) cost p)
    (finite : ∀ v w, E v w → cost v < p → v ∈ F) :
    ∃ K : α → ℝ, ∀ v w, E v w → K v+p ≤ K w+cost v := by
  obtain ⟨H,h,e⟩ := duality none (fun v w a => finite v w a.1)
  let L := cutoff p F.card
  let K := fun v => if cost v < L then H v else ((p*F.card:ℕ):ℝ)+p
  have a (v) : 0 ≤ K v := by
    unfold K
    split
    · exact (h v).1
    positivity
  refine ⟨K,?_⟩
  intro v w ok
  by_cases lo : cost v < L
  · by_cases lo' : cost w < L
    · simpa only [K,ite_eq_left lo,ite_eq_left lo'] using e v w ⟨ok,lo,lo'⟩
    simp only [K,ite_eq_left lo,ite_eq_right lo']
    linarith only [(h v).2,Nat.cast_nonneg (α:=ℝ) (cost v)]
  have b : ((p*F.card+2*p:ℕ):ℝ) ≤ cost v := by exact_mod_cast le_of_not_gt lo
  rw [show K v = _ from ite_eq_right lo]
  push_cast at b ⊢
  linarith only [a w,b]

abbrev State := ℕ × ℕ × ℕ
def price (v : State) := v.2.2

def edge (r d : ℕ) (v w : State) :=
  let x := v.1
  let y := v.2.1
  let u := price v
  let p := price w
  link r d x y u p ∧ y=w.1 ∧ d+p-x-y=w.2.1

def sources (d t : ℕ) : Finset State := range (d+t) ×ˢ (range (d+t) ×ˢ range t)
def cap (d t : ℕ) := cutoff t (sources d t).card
def finiteEdge (r d t : ℕ) := window (edge r d) price (cap d t)

variable {r d t : ℕ}

theorem cap_eq : cap d t = t*((d+t)*((d+t)*t))+2*t := by
  simp only [cap,cutoff,sources,card_product,card_range]

theorem in_sources (v w : State) (h : edge r d v w) (small : price v < t) :
    v ∈ sources d t := by
  have e := h.1.1.2.2.2.1
  simp only [sources,mem_product,mem_range]
  unfold price at small e
  exact ⟨by omega,by omega,small⟩

theorem finite_vertices (v w : State) (h : finiteEdge r d t v w) :
    v ∈ sources d (cap d t) ∧ w ∈ sources d (cap d t) := by
  refine ⟨in_sources v w h.1 h.2.1,?_⟩
  have a := h.1.1.2.1.2.2.2.1
  have b := h.1.2.1
  have c := h.1.2.2
  have e := h.2.2
  simp only [sources,mem_product,mem_range]
  unfold price at a c e
  exact ⟨by omega,by omega,e⟩

theorem of_clear (h : clear (finiteEdge r d t) price t) : ∃ P, transfer r d t P := by
  obtain ⟨H,e⟩ := extend (E:=edge r d) (F:=sources d t) h in_sources
  refine ⟨fun x y u => H (x,y,u)-u,?_⟩
  intro x y u w a
  have s := e (x,y,u) (y,d+w-x-y,w) ⟨a,rfl,rfl⟩
  change H (x,y,u)+t ≤ H (y,d+w-x-y,w)+u at s
  linarith

theorem clear_of_transfer {P : Label} (h : transfer r d t P) : clear (edge r d) price t := by
  rintro ⟨n,y,_,per,valid,bad⟩
  let V := fun i => P (y i).1 (y i).2.1 (price (y i))
  have vp : Function.Periodic V n := fun i => by unfold V;rw [per i]
  have cp : Function.Periodic (fun i => price (y i)) n := fun i => congrArg price (per i)
  have step (i) : V i+t ≤ V (i+1)+price (y (i+1)) := by
    obtain ⟨a,b,c⟩ := valid i
    have f := h _ _ _ _ a
    rw [c] at f
    unfold V
    rw [← b]
    exact f
  have e := sum_le_sum (s:=range n) fun i _ => step i
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Circuit.shift vp,← Nat.cast_sum,Circuit.shift cp] at e
  have s : n*t ≤ ∑ i ∈ range n, price (y i) := by exact_mod_cast le_of_add_le_add_left e
  rw [mul_comm] at s
  exact bad.not_ge s

theorem truncate : clear (edge r d) price t ↔ clear (finiteEdge r d t) price t := by
  constructor
  · rintro h ⟨n,y,a,b,c,e⟩
    exact h ⟨n,y,a,b,fun i => (c i).1,e⟩
  intro h
  obtain ⟨P,p⟩ := of_clear h
  exact clear_of_transfer p

theorem exact_reduction : (∃ B, reduced r d t B) ↔ clear (finiteEdge r d t) price t := by
  rw [← equivalent]
  exact ⟨fun ⟨_,p⟩ => truncate.mp (clear_of_transfer p),of_clear⟩

theorem sufficient (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1))
    (h : clear (finiteEdge r d t) price t) : Claim r d := by
  obtain ⟨_,a⟩ := exact_reduction.mpr h
  exact graph a hr ht hd

end E612.Odd.Mirror
