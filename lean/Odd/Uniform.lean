import Odd.Triples

/-! A uniform tail for the odd problem. Use a constant central layer size
in the first stretch, then a sequence of pairs separated by singletons.
All arithmetic is on actual integer layer sizes. -/
namespace E612.Odd.Uniform
open Finset Row3
variable {k d n a h m : ℕ}

def z (a n : ℕ) := 6*a*n
def right (n a h i : ℕ) := z a n + (i-n)*h

def S (n a h d i : ℕ) : Row3 :=
  if i < n then ⟨6*a*(n-i), d+2*a-z a n, 6*a*(i+1)⟩
  else ⟨1,d-right n a h i, right n a h i+h⟩

def G (n a h d k i : ℕ) : Row3 :=
  if i < n then ⟨3*n,k-3*n,3*n⟩
  else ⟨1,cd (d-right n a h i) (h+1), cd (right n a h i+h) (h+1)⟩

def Q (n a h i : ℕ) : Row3 :=
  if i < n then ⟨2*a,8*a,2*a⟩ else ⟨1,h+1,h+1⟩

structure Fits (k d n a h m : ℕ) : Prop where
  pos : 0 < n ∧ 0 < a ∧ 0 < h ∧ 0 < m
  width : 6*n ≤ k
  bulk : d+2*a ≤ z a n + (k-3*n)*(8*a)
  long : 2*z a n + h < d
  high : h+1 ≤ z a n
  slope : d ≤ (k-2)*(h+1)
  end1 : z a n + m*h < d
  end2 : d ≤ 2*z a n + m*h

theorem after {i : ℕ} (hi : n ≤ i) : right n a h (i+1) = right n a h i + h := by
  unfold right
  rw [show i+1-n = i-n+1 by omega,Nat.succ_mul]
  omega

theorem bounds (H : Fits k d n a h m) {i : ℕ} (lo : n ≤ i) (hi : i < n+m) :
    z a n ≤ right n a h i ∧ right n a h i+h < d := by
  unfold right
  have he := Nat.mul_le_mul_right h (show i-n+1 ≤ m by omega)
  rw [Nat.succ_mul] at he
  have := H.end1
  omega

theorem first_size (hn : 0 < n) : S n a h d 0 = ⟨z a n,d+2*a-z a n,6*a⟩ := by
  simp [S,hn,z]

theorem front (H : Fits k d n a h m) {i : ℕ} (hi : i < n) :
    ok k d (S n a h d i) (G n a h d k i) (Q n a h i) := by
  obtain ⟨hn,ha,_,_⟩ := H.pos
  have step : 6*a*(n-i)+6*a*(i+1) = z a n+6*a := by
    unfold z
    rw [← Nat.mul_add,show n-i+(i+1) = n+1 by omega,Nat.mul_succ]
  have left := Nat.mul_le_mul_left (6*a) (show 1 ≤ n-i by omega)
  have upper := Nat.mul_le_mul_left (6*a) (show i+1 ≤ n by omega)
  have low := Nat.mul_le_mul_left (6*a) (show 1 ≤ i+1 by omega)
  have e : 3*n*(2*a) = z a n := by unfold z; ring
  have zz : 6*a ≤ z a n := (by simpa [z] using Nat.mul_le_mul_left (6*a) hn)
  have := H.long
  have := H.bulk
  have := H.width
  change 6*a*(i+1) ≤ z a n at upper
  simp only [ok,S,G,Q,ite_eq_left hi,e]
  omega

theorem rear (H : Fits k d n a h m) {i : ℕ} (lo : n ≤ i) (hi : i < n+m) :
    ok k d (S n a h d i) (G n a h d k i) (Q n a h i) := by
  obtain ⟨h₁,h₂⟩ := bounds H lo hi
  have bound := H.high
  have hd := H.slope
  have hk := H.width
  have := H.pos
  have pos : 0 < h+1 := by omega
  have pa := cd_pos (d-right n a h i) _ pos (by omega)
  have pb := cd_pos (right n a h i+h) _ pos (by omega)
  have h₃ : (k-1)*(h+1) = (k-2)*(h+1)+(h+1) := by
    rw [show k-1 = k-2+1 by omega,Nat.succ_mul]
  have pair := cd_add (d-right n a h i) (right n a h i+h) (h+1) k pos
    (by omega) (by omega) (by omega)
  simp only [ok,S,G,Q,ite_eq_right (not_lt.mpr lo),Nat.one_mul]
  exact ⟨by decide,pa,pb,by decide,by omega,by omega,le_rfl,cd_le _ _ pos,cd_le _ _ pos,
    le_rfl,by omega,by omega,by omega,pair,by omega⟩

theorem chain (H : Fits k d n a h m) :
    Chain k d (n+m) (S n a h d) (G n a h d k) (Q n a h) := by
  obtain ⟨hn,ha,hh,hm⟩ := H.pos
  have hw := H.width
  have hl := H.long
  have h0 := H.high
  have hz : 6*a ≤ z a n := by simpa [z] using Nat.mul_le_mul_left (6*a) hn
  have hEnd : right n a h (n+m) = z a n + m*h := by simp [right]
  refine ⟨by omega,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases lo : i < n
    · exact front H lo
    · exact rear H (by omega) hi
  · simp [S,G,Q]
  · intro i hi
    by_cases e : i < n
    · have he : 6*a*(i+1)+6*a*(n-(i+1)) = z a n := by
        rw [← Nat.mul_add,show i+1+(n-(i+1)) = n by omega]; rfl
      by_cases e' : i+1 < n
      · simp only [S,G,Q,ite_eq_left e,ite_eq_left e']
        omega
      · have h : i+1 = n := by omega
        simp only [S,G,Q,ite_eq_left e,ite_eq_right e']
        rw [h]
        change _ ∧ d + 2*a ≤ d+2*a-z a n + z a n + 1
        omega
    · have hr := rear H (not_lt.mp e) hi
      have := bounds H (not_lt.mp e) hi
      simp only [S,G,Q,ok,ite_eq_right e,ite_eq_right (by omega : ¬ i+1 < n)] at hr ⊢
      omega
  · intro i hi
    by_cases e : i+1 < n
    · have he : 6*a*(i+1)+6*a*(n-(i+1)) = z a n := by
        rw [← Nat.mul_add,show i+1+(n-(i+1)) = n by omega]; rfl
      simp only [S,Q,ite_eq_left (show i < n by omega),ite_eq_left e]
      omega
    · by_cases e' : i < n
      · simp only [S,Q,ite_eq_left e',ite_eq_right e]
        rw [show i+1 = n by omega,show right n a h n = z a n by simp [right]]
        change d + 1 ≤ z a n + 1 + (d-z a n)
        omega
      · simp only [S,Q,ite_eq_right e',ite_eq_right e,after (not_lt.mp e')]
        omega
  · have := H.end2
    have end1 := H.end1
    have wrap : (S n a h d (n+m)).b ≤ z a n := by
      simp only [S,ite_eq_right (by omega : ¬n+m<n),hEnd]
      omega
    rw [first_size hn]
    simp only [Q,ite_eq_left hn]
    omega
  · rw [first_size hn]
    simp only [Q,G,ite_eq_left hn]
    omega

theorem count (H : Fits k d n a h m) :
    (∑ i ∈ range (3*(n+m)+1), flatten (S n a h d) i) =
    n*(d+8*a) + m*(d+(h+1)) + 1 := by
  have hl := H.long
  rw [sum_range_succ, (vals _ _).1, (chain H).seam.1,flatten,sum_tri,sum_range_add]
  have one : ∀ i ∈ range n, (S n a h d i).a + (S n a h d i).b +
      (S n a h d i).c = d+8*a := by
    intro i hi
    have lt := mem_range.mp hi
    have step : 6*a*(n-i)+6*a*(i+1) = z a n+6*a := by
      unfold z
      rw [← Nat.mul_add,show n-i+(i+1) = n+1 by omega,Nat.mul_succ]
    simp only [S,ite_eq_left lt]
    omega
  have two : ∀ i ∈ range m, (S n a h d (n+i)).a + (S n a h d (n+i)).b +
      (S n a h d (n+i)).c = d+(h+1) := by
    intro i hi
    have lt := mem_range.mp hi
    have := bounds H (by omega : n ≤ n+i) (by omega)
    simp only [S,ite_eq_right (by omega : ¬ n+i < n)]
    omega
  rw [sum_congr rfl one, sum_congr rfl two]
  simp

theorem negative {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t)
    (H : Fits (2*r) (t*(3*r-1)) n a h m)
    (gap : n*(8*a) + m*(h+1) + 1 < (n+m)*t + r*t) :
    ¬Claim r (t*(3*r-1)) := by
  have q := block (chain H)
  refine refute hr ht (by have := q.hp; omega : 2 ≤ 3*(n+m)+1) q.good
    (fun i => by simp [Nat.add_mod_right]) ?_
  let L := 3*(n+m)+1
  let A := flatten (S n a h (t*(3*r-1)))
  have eq : (∑ i ∈ range L, A (i%L)) = ∑ i ∈ range L, A i :=
    sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [eq]
  have hcount : (∑ i ∈ range L, A i) =
      n*(t*(3*r-1)+8*a) + m*(t*(3*r-1)+(h+1)) + 1 := count H
  rw [hcount]
  have he : t*(3*r-1)+t = 3*(r*t) := by
    have e := congrArg (fun x => t*x) (Nat.sub_add_cancel (show 1 ≤ 3*r by omega))
    nlinarith
  nlinarith only [gap,congrArg (fun x => (n+m)*x) he]

end E612.Odd.Uniform
