import Odd.Contacts

/-! Close an actual sequence of nonempty BFS layers without padding,
truncation or changing its sum. The endpoint excess increases by exactly
the size of the newly visible layer. -/
namespace E612.Odd.Scalar
open Palette
variable {k d n : ℕ} {b : ℕ → ℕ}

def wrap (n : ℕ) (b : ℕ → ℕ) (i : ℕ) := b (i%n+1)
def allowance (d : ℕ) (b : ℕ → ℕ) (i : ℕ) := b (i-1)+b i+b (i+1)-d

theorem extend {x y z p q w x' z' p' q' w' : ℕ} (hy : 0 < y)
    (h : Pivot k x y z p q w) (lx : x ≤ x') (lz : z ≤ z')
    (lp : p ≤ p') (lw : w ≤ w') (total : q+x'+z' ≤ q'+x+z) :
    Pivot k x' y z' p' q' w' := by
  obtain ⟨m,hm,hb,hx,hz,he⟩ := h
  have pos : 1 ≤ m := by by_contra! e;rw [show m=0 by omega,zero_mul] at hb;omega
  have e := Nat.mul_le_mul_right (q'-q) pos
  rw [one_mul,Nat.mul_sub] at e
  have := Nat.mul_le_mul_left m (show q ≤ q' by omega)
  have := Nat.mul_le_mul_left (k-m) lp
  have := Nat.mul_le_mul_left (k-m) lw
  rw [Nat.mul_add] at he
  refine ⟨m,hm,?_,?_,?_,?_⟩ <;> try omega
  rw [Nat.mul_add];omega

theorem wrap_word (pos : 0 < n) (zero : b 0 = 0) (out : ∀ i, n ≤ i → b (i+1)=0)
    (live : ∀ i < n, 0 < b (i+1))
    (pivot : ∀ i < n, Pivot k (b i) (b (i+1)) (b (i+2)) (allowance d b i)
      (allowance d b (i+1)) (allowance d b (i+2))) :
    Word k d n (wrap n b) (excess d n (wrap n b)) := by
  let a := wrap n b
  let u := excess d n a
  have pa : Function.Periodic a n := fun i => by simp [a,wrap]
  have pu : Function.Periodic u n := by
    intro i;unfold u excess
    rw [show i+n+(n-1)=i+(n-1)+n by omega,show i+n+1=i+1+n by omega,pa _,pa _,pa _]
  have upper (i : ℕ) : b (i+1) ≤ a i := by
    rcases lt_or_ge i n with h|h
    · simp [a,wrap,Nat.mod_eq_of_lt h]
    rw [out i h];omega
  have back (i : ℕ) : b i ≤ a (i+(n-1)) := by
    cases i with
    | zero => rw [zero];omega
    | succ i => rw [show i.succ+(n-1)=i+n by omega,pa i];exact upper i
  have cap (i : ℕ) : allowance d b i ≤ u (i+(n-1)) := by
    have e : b (i-1) ≤ a (i+(n-1)+(n-1)) := by
      cases i with
      | zero => simp [zero]
      | succ i =>
        rw [show i.succ+(n-1)+(n-1)=i+(n-1)+n by omega,pa _]
        exact back i
    have := back i
    have := upper i
    unfold allowance u excess
    rw [show i+(n-1)+1=i+n by omega,pa i]
    omega
  have atRow (i : ℕ) (hi : i < n) :
      Pivot k (a (i+(n-1))) (a i) (a (i+1)) (u (i+(n-1))) (u i) (u (i+1)) := by
    have b0 : b (i+1) = a i := by simp [a,wrap,Nat.mod_eq_of_lt hi]
    have e := pivot i hi
    have q : 0 < allowance d b (i+1) := by
      by_contra! h
      have y := e.size
      rw [show allowance d b (i+1)=0 by omega,mul_zero] at y
      exact (live i hi).not_ge y
    have cr := cap (i+2)
    rw [show i+2+(n-1)=i+1+n by omega,pu _] at cr
    rw [← b0]
    refine extend (live i hi) e (back i) (upper (i+1)) (cap i) cr ?_
    unfold allowance at q ⊢
    unfold u excess
    simp only [Nat.add_sub_cancel,show i+1+1=i+2 by omega] at q ⊢
    omega
  have all (i : ℕ) : Pivot k (a (i+(n-1))) (a i) (a (i+1)) (u (i+(n-1))) (u i) (u (i+1)) := by
    have qa (j : ℕ) : a (i%n+j) = a (i+j) := by
      rw [← periodic_mod pa (i%n+j),Nat.mod_add_mod,periodic_mod pa]
    have qv (j : ℕ) : u (i%n+j) = u (i+j) := by
      rw [← periodic_mod pu (i%n+j),Nat.mod_add_mod,periodic_mod pu]
    have e := atRow (i%n) (Nat.mod_lt _ pos)
    rwa [periodic_mod pa,periodic_mod pu,qa,qa,qv,qv] at e
  have keep (i : ℕ) : 0 < a i := live _ (Nat.mod_lt i pos)
  have hp (i : ℕ) : 0 < u i := by
    by_contra! neg
    have e := (all i).size
    rw [show u i=0 by omega,mul_zero] at e
    exact (keep i).not_ge e
  change Word k d n a u
  refine ⟨pos,pa,pu,keep,hp,?_,?_⟩
  · intro i
    have e := hp (i+1)
    unfold u excess at e ⊢
    rw [show i+1+(n-1)=i+n by omega,show i+1+1=i+2 by omega,pa _] at e ⊢
    omega
  intro i
  have e := all (i+1)
  rwa [show i+1+(n-1)=i+n by omega,pa _,pu _] at e
end E612.Odd.Scalar
