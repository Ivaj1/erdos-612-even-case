import Odd.WideStep

/-! Average over translations in the directions (1,1), (1,-2), (-2,1).
A layer step permutes these directions. The positive reserves from the
unchanged cells cover all crossings in the sum. -/
namespace E612.Odd.Mesh.Wide
open Finset Grid
open E612.Odd.Mesh.Still (mark Dir total_marks)
variable {p : Params} {r c e f u w : ℕ} {a b g : ℤ} {T : Chart p}

def block (T : Chart p) (r c e u : ℕ) (a b : ℤ) :=
  ∑ i ∈ range (Wide.count p), shifted T r c e u a b i

def total (T : Chart p) (r c e u : ℕ) :=
  block T r c e u 1 1 + block T r c e u 1 (-2) + block T r c e u (-2) 1

def factor (p : Params) : ℤ := (Wide.count p:ℤ)*(3*(p.n:ℤ)*p.den)

theorem reserve_sum (hp : Safe p) (hr : p.rank ≤ r)
    (hg : Dir g) (hs : Dir (b+g)) (w e f : ℕ) :
    0 ≤ ∑ i ∈ range (Wide.count p),
      reserve p w (unit p r) (trans p e b i)
        (trans p f g i - 3*(p.n:ℤ)*(w-(p.t:ℤ))) (trans p f g i) := by
  by_cases hw : w ≠ p.t ∧ w < p.cap
  case neg => simp [reserve,hw]
  let v := 3*(p.n:ℤ)*(w-(p.t:ℤ))
  let m := unit p r
  let d := pitch p
  let x := pos p f - v
  let y := pos p e + pos p f - v
  let A := fun i : ℕ => mark m (x+g*d*i) (x+g*d*i+v)
  let B := fun i : ℕ => mark m (y+(b+g)*d*i) (y+(b+g)*d*i+v)
  let I := range (Wide.count p)
  have ea : ∑ i ∈ I, A i ≤ 1 :=
    total_marks (unit_pos hp.1 hr) (pitch_pos hp) (wide hp hr) (reach hp hw.2) hg x
  have eb : ∑ i ∈ I, B i ≤ 1 :=
    total_marks (unit_pos hp.1 hr) (pitch_pos hp) (wide hp hr) (reach hp hw.2) hs y
  have eq : ∀ i : ℕ,
      reserve p w m (trans p e b i) (trans p f g i-v) (trans p f g i) =
      1-(cost p:ℤ)*(A i+B i) := by
    intro i
    unfold reserve
    rw [ite_eq_left hw]
    unfold trans A B x y d
    congr 4 <;> ring
  change 0 ≤ ∑ i ∈ I, reserve p w m (trans p e b i) (trans p f g i-v) (trans p f g i)
  simp only [eq,sum_sub_distrib,← mul_sum,sum_add_distrib]
  have en : ∑ _i ∈ I, (1:ℤ) = 2*(cost p:ℤ) := by simp [I,Wide.count]
  rw [en]
  have cmp := mul_le_mul_of_nonneg_left (add_le_add ea eb) (Int.natCast_nonneg (cost p))
  linarith only [cmp]

set_option maxHeartbeats 1500000 in
theorem block_move (ok : Local T) (hp : Safe p) (hr : p.rank ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w) (eq : c+e+f = p.t*(3*r-1)+w)
    (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) (hg : -2 ≤ g ∧ g ≤ 2)
    (abc : a+b+g=0) (hg' : Dir g) (hs : Dir (b+g)) :
    block T r c e u a b + factor p*p.t ≤ block T r e f w b g + factor p*w := by
  have all := sum_le_sum (s:=range (Wide.count p)) (fun i hi =>
    move ok hp hr hu hw hw' weight eq ha hb hg abc (mem_range.mp hi))
  have pos := mul_nonneg (show (0:ℤ) ≤ 3*p.n by positivity) (reserve_sum hp hr hg' hs w e f)
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at all
  rw [← mul_sum] at all
  unfold block factor
  linarith only [all,pos]

theorem step (ok : Local T) (hp : Safe p) (hr : p.rank ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w) (eq : c+e+f = p.t*(3*r-1)+w) :
    total T r c e u + 3*factor p*p.t ≤ total T r e f w + 3*factor p*w := by
  have x := block_move (a:=1) (b:=1) (g:=-2) ok hp hr hu hw hw' weight eq
    (by decide) (by decide) (by decide) (by decide) (by unfold Dir; decide) (by unfold Dir; decide)
  have y := block_move (a:=1) (b:=-2) (g:=1) ok hp hr hu hw hw' weight eq
    (by decide) (by decide) (by decide) (by decide) (by unfold Dir; decide) (by unfold Dir; decide)
  have z := block_move (a:=-2) (b:=1) (g:=1) ok hp hr hu hw hw' weight eq
    (by decide) (by decide) (by decide) (by decide) (by unfold Dir; decide) (by unfold Dir; decide)
  unfold total
  linarith only [x,y,z]

end E612.Odd.Mesh.Wide
