import Odd.Arc

namespace E612.Odd.Arc
variable {m d r t g : ℕ}

def cut (m d j : ℕ) := (j+1)*d / (m+2)

theorem sandwich (m d j : ℕ) :
    cut m d j * (m+2) ≤ (j+1)*d ∧ (j+1)*d < (cut m d j + 1)*(m+2) :=
  ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)⟩

theorem ends (_hd : m+2 ≤ d) :
    cut m d 0 ≤ d-cut m d m ∧ d-cut m d m ≤ cut m d 0 + 1 ∧
    d-cut m d m + cut m d 0 ≤ d := by
  obtain ⟨a,b⟩ := sandwich m d 0
  obtain ⟨c,e⟩ := sandwich m d m
  have h₁ : cut m d 0 + cut m d m ≤ d :=
    Nat.le_of_mul_le_mul_right (by nlinarith only [a,c]) (by omega : 0 < m+2)
  have h₂ : d < cut m d 0 + cut m d m + 2 :=
    Nat.lt_of_mul_lt_mul_right (show d*(m+2) < _ by nlinarith only [b,e])
  have h₃ : cut m d 0 ≤ cut m d m := by
    unfold cut; apply Nat.div_le_div_right; nlinarith
  omega

theorem regular (hd : m+2 ≤ d) (j : ℕ) (hj : j < m) :
    let q := cut m d 0 + 1
    q ≤ d-cut m d j ∧ d-cut m d j ≤ (m+1-j)*q ∧
    q ≤ cut m d (j+1) ∧ cut m d (j+1) ≤ (j+2)*q ∧
    cut m d j + q ≤ cut m d (j+1)+1 := by
  intro q
  have pos : 0 < m+2 := by omega
  have hq : 0 < cut m d 0 := by unfold cut; apply Nat.div_pos (by simpa using hd) pos
  obtain ⟨lo,up⟩ := sandwich m d 0
  obtain ⟨a,b⟩ := sandwich m d j
  obtain ⟨c,e⟩ := sandwich m d (j+1)
  have gap : cut m d j + cut m d 0 ≤ cut m d (j+1) := by
    suffices cut m d j + cut m d 0 < cut m d (j+1) + 1 from Nat.le_of_lt_succ this
    apply Nat.lt_of_mul_lt_mul_right (a := m+2)
    nlinarith only [a,lo,e]
  have mono : cut m d 0 ≤ cut m d j := by
    unfold cut; apply Nat.div_le_div_right; nlinarith
  have room : cut m d j + q ≤ d := by
    have h : cut m d j + cut m d 0 < d := by
      apply Nat.lt_of_mul_lt_mul_right (a := m+2)
      nlinarith only [a,lo,Nat.mul_lt_mul_of_pos_right (show j+2 < m+2 by omega)
        (show 0 < d by omega)]
    unfold q; omega
  have le : d ≤ cut m d j + (m+1-j)*q := by
    have eq : m+1-j+j = m+1 := by omega
    have h : d < (cut m d j + 1) + (m+1-j)*q := by
      apply Nat.lt_of_mul_lt_mul_right (a := m+2)
      unfold q
      have x := Nat.mul_le_mul_left (m+1-j) up.le
      have y := congrArg (fun u => u*d) eq
      nlinarith only [b,x,y]
    omega
  have hi : cut m d (j+1) ≤ (j+2)*q := by
    apply Nat.le_of_mul_le_mul_right _ pos
    unfold q
    nlinarith only [c,Nat.mul_le_mul_left (j+2) up.le]
  unfold q at *
  omega

/-- A sufficient test for the closing layers, useful even below the uniform threshold. -/
theorem where_valid (hr : 4 ≤ r) (ht : 0 < t) (hg : 1 ≤ g ∧ g+2 ≤ 2*r)
    (h : let d := t*(3*r-1)
         let τ := 2*r-1
         let b := d/τ
         let a := d - ((τ-1)*d)/τ
         let s := t+τ
         s ≤ b ∧ a ≤ g*(b+1-s) ∧ d-s ≤ (2*r-g)*(a+b-s)) :
    ¬Claim r (t*(3*r-1)) := by
  let m := 2*r-3
  let d := t*(3*r-1)
  have hd : m+2 ≤ d := by
    unfold m d
    exact le_trans (by omega) (Nat.le_mul_of_pos_left (3*r-1) ht)
  have endpts := ends hd
  have eq : cut m d 0 = d/(2*r-1) := by
    rw [cut,zero_add,one_mul,show m+2 = 2*r-1 by unfold m; omega]
  have eq' : cut m d m = ((2*r-1-1)*d)/(2*r-1) := by
    rw [cut,show m+1 = 2*r-1-1 by unfold m; omega,show m+2 = 2*r-1 by unfold m; omega]
  apply negative (m:=m) (g:=g) (q:=cut m d 0+1) (Z:=cut m d) (by omega) ht
  refine ⟨by unfold m; omega, by unfold m; omega, by change 2 ≤ d; omega,
    hg,?_,by omega,?_,?_,regular hd⟩
  · exact ⟨by omega,eq.symm ▸ h.1,endpts.1,endpts.2.2⟩
  · rw [eq,eq']; exact h.2.1
  · rw [eq,eq']; exact h.2.2

/-- The integer endpoint sizes differ by at most one. -/
theorem flank (hr : 4 ≤ r) (ht : 0 < t) :
    let d := t*(3*r-1)
    let τ := 2*r-1
    let b := d/τ
    let a := d - ((τ-1)*d)/τ
    b ≤ a ∧ a ≤ b+1 ∧ (3*t)*τ + t < (2*b+2)*τ := by
  intro d τ b a
  have e : 2*r-3+2 = τ := by unfold τ; omega
  have h : 2*r-3+2 ≤ d := le_trans (by omega) (Nat.le_mul_of_pos_left (3*r-1) ht)
  have h₁ := ends h
  unfold cut at h₁
  rw [e,zero_add,one_mul,show 2*r-3+1 = τ-1 by unfold τ; omega] at h₁
  refine ⟨h₁.1,h₁.2.1,?_⟩
  have hh : d < (b+1)*τ := (Nat.div_lt_iff_lt_mul (by unfold τ; omega)).mp
    (Nat.lt_succ_self _)
  have id : 2*d = (3*t)*τ+t := by
    unfold d
    have fac : 2*(3*r-1) = 3*τ+1 := by unfold τ; omega
    rw [mul_left_comm,fac]; ring
  nlinarith only [id,hh]

/-- Three classes on each shoulder, already sufficient at 3(2r−1)². -/
theorem three (hr : 4 ≤ r) (ht : 3*(2*r-1)^2 ≤ t) :
    ¬Claim r (t*(3*r-1)) := by
  let τ := 2*r-1
  have hp : 0 < τ := by unfold τ; omega
  have ht' : 0 < t := lt_of_lt_of_le (by change 0 < 3*τ^2; positivity) ht
  apply where_valid (g:=3) hr ht' (by omega)
  intro d τ' b a s
  obtain ⟨ha,hb,h₀⟩ := flank hr ht'
  change 3*t*τ+t < (2*b+2)*τ at h₀
  change 3*τ^2 ≤ t at ht
  have h₁ : 3*t + 3*τ < 2*b+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=τ)
    nlinarith only [ht,h₀]
  change b ≤ a at ha
  change a ≤ b+1 at hb
  have h₂ : s = t+τ := rfl
  have h₃ : 2*t ≤ a+b-s := by omega
  have h₄ : d ≤ (2*r-3)*(2*t) + s := by
    have coef : 3*r-1 ≤ 2*(2*r-3) + 1 := by omega
    unfold d
    nlinarith only [Nat.mul_le_mul_left t coef,h₂, Nat.zero_le τ]
  exact ⟨by omega,by omega, (Nat.sub_le_iff_le_add.mpr h₄).trans (Nat.mul_le_mul_left _ h₃)⟩

/-- A fourth class on each shoulder yields a linear threshold in r. -/
theorem four (hr : 6 ≤ r) (ht : 12*(2*r-1) ≤ t) :
    ¬Claim r (t*(3*r-1)) := by
  have ht' : 0 < t := by omega
  apply where_valid (g:=4) (by omega) ht' (by omega)
  intro d τ b a s
  obtain ⟨ha,hb,h₀⟩ := flank (by omega : 4 ≤ r) ht'
  change 3*t*τ+t < (2*b+2)*τ at h₀
  change 12*τ ≤ t at ht
  have h₁ : 3*t+12 < 2*b+2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=τ)
    nlinarith only [ht,h₀]
  change b ≤ a at ha
  change a ≤ b+1 at hb
  have h₂ : s = t+τ := rfl
  have hτ : τ+1 = 2*r := by unfold τ; omega
  refine ⟨by omega,by omega,?_⟩
  have est : 2*t+10 ≤ (a+b-s)+τ := by omega
  have e₁ : (2*r-4)+4 = 2*r := by omega
  have e₂ : (3*r-1)+1 = 3*r := by omega
  have e₃ : (r-6)+6 = r := by omega
  have e₄ := Nat.mul_le_mul_left (r-6) ht
  have e₅ : 0 ≤ (r-6)^2 := Nat.zero_le _
  have hh : (3*r-1)*t+(2*r-4)*τ ≤ (2*r-4)*(2*t+10) + s := by
    zify at *
    rw [show (↑(3*r-1) : ℤ) = 3*r-1 by omega,
      show (↑(2*r-4) : ℤ) = 2*r-4 by omega]
    rw [show (↑(r-6) : ℤ) = r-6 by omega] at e₄ e₅
    rw [show (τ:ℤ) = 2*r-1 by omega] at e₄ h₂ ⊢
    nlinarith only [e₄,e₅,h₂,hr]
  apply Nat.sub_le_iff_le_add.mpr
  unfold d
  nlinarith only [hh,Nat.mul_le_mul_left (2*r-4) est]

end E612.Odd.Arc
