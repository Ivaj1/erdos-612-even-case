import Odd.Necessity

/-! Periodic counterexamples. Reuse the graph constructions and capping
lemmas of E612full, with a new inequality for the original odd target. -/
namespace E612.Odd
open Finset
variable {r t p j c b : ℕ}

theorem refute {A G Q : ℕ → ℕ} (hr : 2 ≤ r) (ht : 0 < t) (hp : 2 ≤ p)
    (h : Good (2*r) p (t*(3*r-1)) A G Q) (perA : ∀ i, A (i+p) = A i)
    (loss : (∑ i ∈ range p, A i) < r*t*p) : ¬Claim r (t*(3*r-1)) := by
  intro hc
  refine loss.not_ge (no_loss hr ht hc p _ (4*(t*(3*r-1))) ?_)
  intro m hm
  obtain ⟨V,f,H,g,h₁,h₂,h₃,h₄,h₅⟩ := capped _ _ _ _ _ _ h hp m hm
  rw [sum_blocks _ _ perA] at h₅
  exact ⟨V,f,H,g,h₁,h₂,h₃,by omega,h₅⟩

abbrev Block := List (List ℕ)
def mass (r p : ℕ) (T : Block) := ∑ i ∈ range p, lsz (2*r) (ent p T) i

theorem colored {T : Block} (hr : 2 ≤ r) (ht : 0 < t)
    (h : CRow (2*r) p (t*(3*r-1)) j c T)
    (loss : mass r p T < r*t*p) : ¬Claim r (t*(3*r-1)) := by
  intro hc
  refine loss.not_ge (no_loss hr ht hc p _ (4*(t*(3*r-1))) ?_)
  intro m hm
  obtain ⟨V,f,H,g,h₁,h₂,h₃,h₄,h₅⟩ :=
    ccapped h (by omega) (Nat.mul_pos ht (by omega)) m hm
  rw [sum_blocks _ p (by intro i; simp only [lsz,ent,Nat.add_mod_right])] at h₅
  exact ⟨V,f,H,g,h₁,h₂,h₃,by omega,h₅⟩

/-- T is an increment to a base B. Zero weights in the increment are allowed.
All occupied classes of B have their degree checked, including classes
whose increment is zero. Keep a common witness of exact minimum degree. -/
def Increment (k p d j c : ℕ) (B T : Block) : Prop :=
  (∀ i < p, ∀ z < k,
    (0 < ent p T (i+1) z → 0 < ent p B (i+1) z) ∧
    (0 < ent p B (i+1) z →
    d + (ent p T i z + ent p T (i+1) z + ent p T (i+2) z)
      ≤ lsz k (ent p T) i + lsz k (ent p T) (i+1) + lsz k (ent p T) (i+2))) ∧
  lsz k (ent p T) j + lsz k (ent p T) (j+1) + lsz k (ent p T) (j+2)
    ≤ d + (ent p T j c + ent p T (j+1) c + ent p T (j+2) c)

instance (k p d j c : ℕ) (B T : Block) : Decidable (Increment k p d j c B T) := by
  unfold Increment; infer_instance

theorem progression {B T : Block} (hr : 2 ≤ r) (hb : 0 < b)
    (base : CRow (2*r) p (b*(3*r-1)) j c B)
    (loss : mass r p B < r*b*p)
    (inc : Increment (2*r) p (t*(3*r-1)) j c B T)
    (weak : mass r p T ≤ r*t*p) (m : ℕ) : ¬Claim r ((b+m*t)*(3*r-1)) := by
  obtain ⟨d₁,e₁,⟨x,hx,x0,x1,ax⟩,⟨y,hy,y0,ay⟩,⟨z,hz,z1,az⟩,hj,hc,bpos,tight⟩ := base
  let U := List.ofFn (fun i : Fin p => List.ofFn (fun v : Fin (2*r) =>
    ent p B i v + m * ent p T i v))
  have read : ∀ i v, v < 2*r → ent p U i v = ent p B i v + m * ent p T i v := by
    intro i v hv
    have hi : i%p < p := Nat.mod_lt i (by omega)
    simp [U,ent,List.getD_eq_getElem?_getD,hi,hv]
  have size : ∀ i, lsz (2*r) (ent p U) i =
      lsz (2*r) (ent p B) i + m * lsz (2*r) (ent p T) i := by
    intro i
    unfold lsz
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun v hv => read _ _ (mem_range.mp hv)
  have pos : ∀ i v, v < 2*r → 0 < ent p B i v → 0 < ent p U i v := by
    intro i v hv h
    rw [read _ _ hv]; omega
  have occupied : ∀ i < p, ∀ v < 2*r, 0 < ent p U (i+1) v → 0 < ent p B (i+1) v := by
    intro i hi v hv hu
    rw [read _ _ hv] at hu
    by_contra hn
    have eq := Nat.eq_zero_of_not_pos (mt (inc.1 i hi v hv).1 hn)
    rw [eq,Nat.mul_zero] at hu
    omega
  apply colored (p := p) (j := j) (c := c) (T := U) hr (by omega)
  · refine ⟨?_,?_,⟨x,hx,x0,x1,pos _ x hx ax⟩,⟨y,hy,y0,pos _ y hy ay⟩,
      ⟨z,hz,z1,pos _ z hz az⟩,hj,hc,pos _ c hc bpos,?_⟩
    · intro i hi v hv hu
      have h0 := occupied i hi v hv hu
      have h₁ := d₁ i hi v hv h0
      have h₂ := Nat.mul_le_mul_left m ((inc.1 i hi v hv).2 h0)
      simp only [read _ v hv,size,Nat.add_mul,Nat.mul_assoc]
      simp only [Nat.mul_add] at h₂
      omega
    · intro i hi v hv hu
      obtain ⟨q,hq,hne,hpos⟩ := e₁ i hi v hv (occupied i hi v hv hu)
      exact ⟨q,hq,hne,pos _ q hq hpos⟩
    · have h₂ := Nat.mul_le_mul_left m inc.2
      simp only [read _ c hc,size,Nat.add_mul,Nat.mul_assoc]
      simp only [Nat.mul_add] at h₂
      omega
  · have ht := Nat.mul_le_mul_left m weak
    unfold mass at *
    simp only [size,sum_add_distrib,← mul_sum]
    rw [show r*(b+m*t)*p = r*b*p + m*(r*t*p) by ring]
    omega
end E612.Odd
