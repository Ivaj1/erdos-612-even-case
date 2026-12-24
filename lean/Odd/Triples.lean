import Odd.Blocks

/-! A sequence of triples with one extra vertex at the seam.
This form allows two different arithmetic progressions in the same block. -/
namespace E612.Odd
open Finset

structure Row3 where
  a : ℕ
  b : ℕ
  c : ℕ

namespace Row3
def flatten (T : ℕ → Row3) := tri (fun i => (T i).a) (fun i => (T i).b) (fun i => (T i).c)
theorem vals (T : ℕ → Row3) (j : ℕ) :
    flatten T (3*j) = (T j).a ∧ flatten T (3*j+1) = (T j).b ∧
    flatten T (3*j+2) = (T j).c ∧ flatten T (3*j+3) = (T (j+1)).a ∧
    flatten T (3*j+4) = (T (j+1)).b := by
  unfold flatten
  rw [tri0,tri1,tri2,show 3*j+3 = 3*(j+1) by omega, show 3*j+4 = 3*(j+1)+1 by omega,tri0,tri1]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def ok (k d : ℕ) (A G Q : Row3) : Prop :=
  0 < G.a ∧ 0 < G.b ∧ 0 < G.c ∧
  0 < A.a ∧ 0 < A.b ∧ 0 < A.c ∧
  A.a ≤ G.a*Q.a ∧ A.b ≤ G.b*Q.b ∧ A.c ≤ G.c*Q.c ∧
  Q.a ≤ A.a ∧ Q.b ≤ A.b ∧ Q.c ≤ A.c ∧
  G.a+G.b ≤ k ∧ G.b+G.c ≤ k ∧ d+Q.b ≤ A.a+A.b+A.c

variable {k d n : ℕ} {A G Q : ℕ → Row3}

structure Chain (k d n : ℕ) (A G Q : ℕ → Row3) : Prop where
  len : 1 ≤ n
  regular : ∀ i < n, ok k d (A i) (G i) (Q i)
  seam : (A n).a = 1 ∧ (G n).a = 1 ∧ (Q n).a = 1
  side : ∀ i < n, (G i).c + (G (i+1)).a ≤ k ∧ d + (Q i).c ≤ (A i).b+(A i).c+(A (i+1)).a
  next : ∀ i < n, d + (Q (i+1)).a ≤ (A i).c+(A (i+1)).a+(A (i+1)).b
  wrap : (A n).b ≤ (A 0).a ∧ d + (Q 0).a ≤ 1 + (A 0).a + (A 0).b
  first : (A 0).a < d ∧ (Q 0).a+(A 0).a ≤ d+(A 0).b ∧ 2+(G 0).a ≤ k ∧ 3 ≤ k

theorem block (h : Chain k d n A G Q) :
    Blk k (3*n+1) d (flatten A) (flatten G) (flatten Q) := by
  let P := fun i => 0 < flatten G i ∧ 0 < flatten A i ∧
    flatten A i ≤ flatten G i * flatten Q i ∧ flatten Q i ≤ flatten A i ∧
    (i+1 < 3*n+1 → flatten G i + flatten G (i+1) ≤ k) ∧
    (i+2 < 3*n+1 → d + flatten Q (i+1) ≤ flatten A i + flatten A (i+1) + flatten A (i+2))
  have each : ∀ i < n, P (3*i) ∧ P (3*i+1) ∧ P (3*i+2) := by
    intro i hi
    have hh := h.regular i hi
    unfold ok at hh
    have hs := h.side i hi
    have ht := h.next i hi
    obtain ⟨a,b,c,e,f⟩ := vals A i
    obtain ⟨j,l,m,o,_⟩ := vals G i
    obtain ⟨u,v,w,x,_⟩ := vals Q i
    dsimp only [P]
    simp only [Nat.add_assoc, Nat.reduceAdd,a,b,c,e,f,j,l,m,o,u,v,w,x]
    omega
  have sc := h.seam
  have len := h.len
  have w := h.wrap
  have first := h.first
  have v0 : ∀ T, flatten T 0 = (T 0).a := fun T => (vals T 0).1
  have v1 : ∀ T, flatten T 1 = (T 0).b := fun T => (vals T 0).2.1
  have vn : ∀ T, flatten T (3*n) = (T n).a := fun T => (vals T n).1
  have loc : ∀ i < 3*n+1, P i := by
    intro i hi
    by_cases e : i = 3*n
    · subst i
      dsimp only [P]
      rw [vn,vn,vn,sc.1,sc.2.1,sc.2.2]
      omega
    · obtain ⟨h₀,h₁,h₂⟩ := each (i/3) (by omega)
      obtain e|e|e : i = 3*(i/3) ∨ i = 3*(i/3)+1 ∨ i = 3*(i/3)+2 := by omega
      all_goals rwa [e]
  refine ⟨by omega,fun i hi => (loc i hi).1,fun i hi => (loc i hi).2.1,
    fun i hi => (loc i hi).2.2.1,fun i hi => (loc i hi).2.2.2.1,
    fun i hi => (loc i (by omega)).2.2.2.2.1 hi,?_,
    fun i hi => (loc i (by omega)).2.2.2.2.2 hi,?_,?_,?_,?_,?_,?_⟩
  · rw [Nat.add_sub_cancel,vn,v0]; omega
  · have last := h.next (n-1) (by omega)
    rw [Nat.sub_add_cancel len] at last
    rw [Nat.add_sub_cancel,vn,v0,vn,show 3*n+1-2 = 3*(n-1)+2 by omega,(vals A (n-1)).2.2.1]
    omega
  · rw [Nat.add_sub_cancel,v0,vn,v0,v1]; omega
  · rw [v0]; omega
  · rw [v0,v0,v1]; omega
  · rw [v0]; omega
  · rw [Nat.add_sub_cancel,vn]; omega

end Row3
end E612.Odd
