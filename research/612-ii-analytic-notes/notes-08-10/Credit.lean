import Allocation
namespace E612.Discharge
open HalfCore
open scoped Classical
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r d M : Int} {a u b g v W : Seq} {i j k n : Nat}

theorem transfer (s : Account r d M a u b g v W) (ix : 1≤i)
    (l : ∀ x, x≤k → b (i+2*x)<0) (p : ∀ x, x<k → 0<b (i+2*x+1))
    (len : j+n=k) :
    incoming u i k j*g (i+2*j-1) +
      2*gain (wt (demand (oddAt u i) (evenAt u i)) (oddAt g i))
        (wt (room k (oddAt u i) (evenAt u i)) (minusAt g i)) j n +
      total W (i+2*j) (2*n+1) ≤ 0 := by
  induction n generalizing j with
  | zero =>
    obtain ⟨e,z⟩ := bounds s l p (j:=j) (by omega)
    have h := supply (path s l p) (i:=j) (by omega)
    have w := storeLow s ix l p (j:=j) (by omega) _ 0 e (by decide)
      z (by have := s.hu (i+2*j+1); omega) (by rw [Int.add_zero]; exact h)
    rw [Int.zero_mul,Int.add_zero] at w
    simp only [gain,total]
    omega
  | succ n ih =>
    have pre := ih (j:=j+1) (by omega)
    obtain ⟨e,z⟩ := bounds s l p (j:=j) (by omega)
    have h : incoming u i k j≤stock u i k j := supply (path s l p) (by omega)
    have nxt : incoming u i k (j+1)=max 0 (incoming u i k j+owes u i j-stock u i k j) := rfl
    have val : owes u i j=2*demand (oddAt u i) (evenAt u i) j := by
      unfold owes req demand
      split <;> omega
    have ds : 0≤owes u i j ∧ owes u i j≤2*u (i+2*j+1) := by
      have := s.hu (i+2*j+1)
      unfold owes req oddAt
      split <;> omega
    have cap : incoming u i k j + (owes u i j-incoming u i k (j+1)) ≤ stock u i k j := by omega
    have m := storeLow s ix l p (j:=j) (by omega) _ _ e (by omega) z (by omega) cap
    rw [show i+2*(j+1)-1=i+2*j+1 by omega] at pre
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,total,total,
      show i+2*j+1+1=i+2*(j+1) by omega, s.highZero _ (p j (by omega)),gain]
    have eq : (owes u i j-incoming u i k (j+1))*g (i+2*j+1) =
        2*wt (demand (oddAt u i) (evenAt u i)) (oddAt g i) j -
        incoming u i k (j+1)*g (i+2*j+1) := by
      rw [Int.sub_mul,val,Int.mul_assoc]; rfl
    rw [eq] at m
    omega

theorem addRebate (M : Int) (v W : Seq) (i n : Nat) :
    total (rebate M v W) i n = 2*M*total v i n + total W i n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih => rw [total,total,total,ih]; unfold rebate; grind

theorem arcPaid (s : Account r d M a u b g v W) (ix : 1≤i)
    (l : ∀ x, x≤k → b (i+2*x)<0) (p : ∀ x, x<k → 0<b (i+2*x+1)) :
    total (rebate M v W) i (2*k+1)≤0 := by
  have c := transfer s ix l p (j:=0) (n:=k) (by omega)
  rw [show incoming u i k 0=0 from rfl,Int.zero_mul,Int.zero_add] at c
  have z := scaleArc s.toLine i 0 k (by intros; exact l _ (by omega)) (by intros; exact p _ (by omega))
  rw [exactLoss (path s l p).toChain _ _ (by omega)] at z
  simp only [Nat.mul_zero,Nat.add_zero] at c z
  have pr : prev (oddAt u i) (evenAt u i) (minusAt g i) 0=0 := by simp [prev]
  rw [addRebate,Int.mul_assoc, z]
  omega

theorem atLow (s : Account r d M a u b g v W) (ix : 1≤i)
    (x : b i≤0) : rebate M v W i≤0 := by
  have e := s.budget i ix x 0 0 (by decide) (by decide)
    (by have := s.hu (i-1); omega) (by have := s.hu (i+1); omega) (by have := s.hu i; omega)
  unfold rebate
  rw [s.low i x]
  simp only [Int.zero_mul,Int.zero_add] at e
  omega

theorem intervalPaid (s : Account r d M a u b g v W) (ix : 1≤i)
    (x : b i≤0) (y : b (i+n)≤0) : total (rebate M v W) i (n+1)≤0 := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases h : ∃ j, j<n ∧ b (i+j)≤0 ∧ b (i+j+1)≤0
    · obtain ⟨j,l,p,q⟩ := h
      have h0 := ih j l (i:=i) ix x p
      have h1 := ih (n-(j+1)) (by omega) (i:=i+j+1) (by omega) q
        (by rw [show i+j+1+(n-(j+1))=i+n by omega]; exact y)
      rw [show n+1=j+1+(n-(j+1)+1) by omega,join,show i+(j+1)=i+j+1 by omega]
      omega
    by_cases e : n=0
    · subst n; have := atLow s ix x; rw [total,total]; omega
    have next (j : Nat) (l : j<n) (q : b (i+j)≤0) : 0<b (i+j+1) :=
      Int.not_le.mp (fun a => h ⟨j,l,q,a⟩)
    have ev (j : Nat) (l : 2*j≤n) : b (i+2*j)≤0 := by
      induction j with
      | zero => simpa using x
      | succ j ih =>
        have z := (adjacent s.toLine (i+2*j+1)).1 (next (2*j) (by omega) (ih (by omega)))
        rw [show i+2*(j+1)=i+2*j+1+1 by omega]
        omega
    have od (j : Nat) (l : 2*j<n) : 0<b (i+2*j+1) := next _ l (ev _ (by omega))
    have ne : n=2*(n/2) := by
      by_cases q : n=2*(n/2)
      · exact q
      have v := od (n/2) (by omega)
      rw [show i+2*(n/2)+1=i+n by omega] at v
      omega
    have ev' (j : Nat) (l : j≤n/2) : b (i+2*j)<0 := by
      by_cases w : 2*j<n
      · exact (adjacent s.toLine (i+2*j)).2 (od j w)
      have q := (adjacent s.toLine (i+2*(j-1)+1)).1 (od (j-1) (by omega))
      rw [show i+2*(j-1)+1+1=i+2*j by omega] at q
      exact q
    have c := arcPaid s ix ev' (by intro j l; exact od j (by omega))
    rw [←ne] at c
    exact c

theorem cyclePaid (s : Account r d M a u b g v W)
    (p : per n (rebate M v W)) (q : per n b) :
    2*M*total v 0 n + total W 0 n≤0 := by
  let F := rebate M v W
  have low : ∃ i, 1≤i ∧ b i≤0 := by
    by_cases l : b 1≤0
    · exact ⟨1,by decide,l⟩
    exact ⟨2,by decide, Int.le_of_lt ((adjacent s.toLine 1).1 (by omega))⟩
  obtain ⟨i,ix,l⟩ := low
  let k := (-F i).toNat+1
  have h := intervalPaid (n:=n*k) s ix l (by rw [periodMul q]; exact l)
  rw [join,laps p,total,total,periodMul p] at h
  rw [←addRebate]
  by_cases w : 0<total (rebate M v W) 0 n
  · have := Int.mul_nonneg (show 0≤(k:Int) by omega)
      (show 0≤total (rebate M v W) 0 n-1 by omega)
    rw [Int.mul_sub,Int.mul_one] at this
    unfold k F at *
    omega
  omega
end E612.Discharge
