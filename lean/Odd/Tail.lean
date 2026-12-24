import Odd.Uniform

/-! An absolute bound on the multiplier for all large ranks. -/
namespace E612.Odd.Uniform

variable {d r t n a h m : ℕ}

theorem estimates (hr : 180 ≤ r) (ht : 200 ≤ t)
    (hd : d = t*(3*r-1)) (hn : n = r/18) (ha : a = (t+4)/5)
    (hh : h = d/(2*r-2)) :
    0 < a ∧ 0 < n ∧ t ≤ h ∧ h ≤ 2*t ∧ 2*r ≤ 2*z a n ∧
      h+1 ≤ z a n ∧ 2*z a n + h < d ∧ d+2*a ≤ z a n + (2*r-3*n)*(8*a) := by
  have de : d+t = 3*r*t := by
    rw [hd]
    have e := congrArg (fun x : ℕ => t*x) (Nat.sub_add_cancel (show 1 ≤ 3*r by omega))
    nlinarith only [e]
  have ht' : t ≤ h := by
    rw [hh]
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [hd]; exact Nat.mul_le_mul_left _ (by omega)
  have ht'' : h ≤ 2*t := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*r-2)
    rw [hh]
    apply (Nat.div_mul_le_self _ _).trans
    have e : 3*r-1 ≤ 2*(2*r-2) := by omega
    rw [hd]
    exact (Nat.mul_le_mul_left t e).trans_eq (by ring)
  have z₀ : 6*t*n ≤ 5*z a n := by
    unfold z
    nlinarith only [Nat.mul_le_mul_right n (by omega : t ≤ 5*a)]
  have z₁ : 2*r ≤ 2*z a n := by
    have h₁ := Nat.mul_le_mul_right n ht
    change 200*n ≤ t*n at h₁
    rw [Nat.mul_assoc] at z₀
    omega
  have z₂ : h+1 ≤ z a n := by
    have h₂ := Nat.mul_le_mul_left t (by omega : 10 ≤ n)
    rw [mul_comm t n] at h₂
    rw [mul_assoc, mul_comm t n] at z₀
    omega
  have z₃ : 2*z a n + h < d := by
    unfold z
    nlinarith only [de,ht'',ht, Nat.mul_le_mul_left t (by omega : 18*n+2 ≤ 2*r),
      Nat.mul_le_mul_right n (by omega : 2*a ≤ t), Nat.mul_le_mul_right t hr,Nat.zero_le n, Nat.zero_le (t*n)]
  have z₄ : d+2*a ≤ z a n + (2*r-3*n)*(8*a) := by
    have x := congrArg (fun v => v*(8*a)) (Nat.sub_add_cancel (by omega : 3*n ≤ 2*r))
    have y := Nat.mul_le_mul_left a (by omega : 18*n ≤ r)
    have w := Nat.mul_le_mul_right (3*r-1) (by omega : t ≤ 5*a)
    have v := congrArg (fun v => a*v) (Nat.sub_add_cancel (by omega : 1 ≤ 3*r))
    unfold z
    nlinarith only [hd,x,y,w,v,Nat.zero_le a]
  exact ⟨by omega,by omega,ht',ht'',z₁,z₂,z₃,z₄⟩

theorem tail (hr : 180 ≤ r) (ht : 200 ≤ t)
    (enough : 5*t+120*(r/18)+110 < 3*(r/18)*t/5) :
    ¬Claim r (t*(3*r-1)) := by
  let n := r/18
  let a := (t+4)/5
  let d := t*(3*r-1)
  let h := d/(2*r-2)
  obtain ⟨ha,hn,hlo,hhi,hz,hz',long,bulk⟩ := estimates hr ht
    (rfl : d = t*(3*r-1)) (rfl : n = r/18) (rfl : a = (t+4)/5) (rfl : h = d/(2*r-2))
  have hp : 0 < h := by omega
  have kpos : 0 < 2*r-2 := by omega
  have hdiv : h*(2*r-2) ≤ d := Nat.div_mul_le_self _ _
  have hs : d < (2*r-2)*(h+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul kpos).mp (Nat.lt_succ_self _)
  let m := cd (d-2*z a n) h
  have lm : d-2*z a n ≤ m*h := cd_le _ _ hp
  have um : m*h < d-2*z a n + h := by
    have e := Nat.div_mul_le_self (d-2*z a n+h-1) h
    unfold m cd
    omega
  have hm : 0 < m := cd_pos _ _ hp (by omega)
  have hm' : m ≤ 2*r-2 := by
    have e : d-2*z a n ≤ (2*r-2)*h := by rw [Nat.mul_succ] at hs; omega
    suffices m < 2*r-2+1 from Nat.le_of_lt_succ this
    apply Nat.lt_of_mul_lt_mul_right (a:=h)
    rw [Nat.succ_mul]; omega
  have hfit : Fits (2*r) d n a h m :=
    ⟨⟨hn,ha,hp,hm⟩,by unfold n; omega,bulk,long,hz',hs.le,by omega,by omega⟩
  apply negative (by omega) (by omega) hfit
  have de : d+t = 3*r*t := by
    unfold d
    have e := congrArg (fun x : ℕ => t*x) (Nat.sub_add_cancel (show 1 ≤ 3*r by omega))
    nlinarith only [e]
  have err : 2*m*h ≤ 3*m*t+4*t := by
    by_cases ge : 2*h ≤ 3*t
    · nlinarith only [Nat.mul_le_mul_left m ge,Nat.zero_le t]
    have h₁ := Nat.mul_le_mul_right (2*h-3*t) hm'
    have h₂ := congrArg (fun i => i*m) (Nat.sub_add_cancel (le_of_not_ge ge))
    have h₃ := congrArg (fun i => i*(2*r-2)) (Nat.sub_add_cancel (le_of_not_ge ge))
    have h₄ := congrArg (fun i => i*t) (Nat.sub_add_cancel (show 2 ≤ 2*r by omega))
    nlinarith only [h₁,h₂,h₃,h₄,hdiv,de]
  have h₁ : 5*a ≤ t+4 := by unfold a; omega
  have h₂ : 2*r ≤ 36*n+34 := by unfold n; omega
  have h₃ : m*h + 2*z a n < d+h := by omega
  have h₄ : 5*(5*t+120*n+110) < 3*n*t := by
    change 5*t+120*n+110 < 3*n*t/5 at enough
    omega
  unfold z at h₃
  nlinarith only [de,err,hm',hhi,h₂,h₃,h₄,Nat.mul_le_mul_left n h₁,
    Nat.zero_le n,Nat.sub_le (2*r) 2]

theorem large_rank (hr : 256 ≤ r) (ht : 768 ≤ t) : ¬Claim r (t*(3*r-1)) := by
  apply tail (by omega) (by omega)
  have hp := Nat.mul_le_mul_left (r/18-14) ht
  have he := congrArg (fun x => x*t) (Nat.sub_add_cancel (show 14 ≤ r/18 by omega))
  rw [Nat.mul_comm _ 768] at hp
  rw [Nat.add_mul] at he
  rw [Nat.mul_assoc]
  omega

end E612.Odd.Uniform
