import Odd.CrossGate

/-! Partial data audit for the three external surfaces. Encode nine
nonnegative integers per face. The height is stored with offset unit.
The tests in this module concern vertex heights and unbounded tails.
They do not check the finite gate box or construct the traces. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 4200000
def unit : ℕ := 100000000000
def base : ℕ := 10000000000000

structure Params where
  t : ℕ
  r : ℕ
  stop : ℕ

def eight : Params := ⟨8,193,50⟩
def nine : Params := ⟨9,3000,60⟩
def middle : Params := ⟨9,1600,60⟩

structure Point where
  x : ℕ
  z : ℕ
  h : ℕ

def unpack (n : ℕ) : Point := ⟨n % base, n / base % base, n / (base*base) % base⟩

def vertex (s : Params) (v : Point) : Bool :=
  let m := (v.h-unit)+(unit-v.h)
  decide (v.z ≤ v.x) && (!(v.z==v.x) || m==0) &&
  if s.t==8 then decide (100*(v.x+v.z+8*m)≤1168*unit)
  else
    let a := if s.r==3000 then 133 else 22
    let b := if s.r==3000 then 610 else 171
    decide (s.r*(8*m+v.x+v.z)+a*unit ≤ 14*s.r*unit) &&
      decide (5*s.r*(16*m+2*v.x+v.z)+b*unit ≤ 135*s.r*unit)

structure Tail where
  d : ℕ
  p : ℕ
  q : ℕ
  w : ℕ

def tri (a b c : Point) : Tail :=
  let D := a.x*b.z+b.x*c.z+c.x*a.z-(a.x*c.z+b.x*a.z+c.x*b.z)
  let g := a.h*b.z+b.h*c.z+c.h*a.z
  let g' := a.h*c.z+b.h*a.z+c.h*b.z
  let h := a.x*b.h+b.x*c.h+c.x*a.h
  let h' := a.x*c.h+b.x*a.h+c.x*b.h
  ⟨D,D+h-h',D+g+h'-(g'+h),D+g'-g⟩

def test (s : Params) (v : Tail) (p q w : ℕ) : Prop :=
  s.r*(3*s.t*v.d)+(q-s.t)*v.d ≤ s.r*(p*v.p+q*v.q+w*v.w)

instance (s : Params) (v : Tail) (p q w : ℕ) : Decidable (test s v p q w) := by
  unfold test;infer_instance

def valid (s : Params) (v : Tail) : Bool :=
  decide (0<v.d) && (v.p+v.q+v.w==3*v.d) && decide (v.d ≤ s.r*v.q) &&
  decide (test s v s.stop 6 1) && decide (test s v 1 s.stop 1) && decide (test s v 1 6 s.stop)

def good (s : Params) (v : ℕ) : Bool :=
  let a := unpack v
  let b := unpack (v/(base^3))
  let c := unpack (v/(base^6))
  vertex s a && vertex s b && vertex s c && valid s (tri a b c)

variable {s : Params} {v : Tail} {p q w p₀ q₀ w₀ : ℕ}
theorem higher (h : v.d ≤ s.r*v.q) (ok : test s v p₀ q₀ w₀)
    (hp : p₀≤p) (hq : q₀≤q) (hw : w₀≤w) : test s v p q w := by
  have delta : (q-s.t)*v.d ≤ (q₀-s.t)*v.d+(q-q₀)*v.d := by
    rw [←add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have ex := Nat.mul_le_mul_left (q-q₀) h
  have eq : s.r*(q*v.q) = s.r*(q₀*v.q)+(q-q₀)*(s.r*v.q) := by
    calc
      _ = s.r*((q₀+(q-q₀))*v.q) := by rw [Nat.add_sub_of_le hq]
      _ = _ := by ring
  have xp := Nat.mul_le_mul_left s.r (Nat.mul_le_mul_right v.p hp)
  have xw := Nat.mul_le_mul_left s.r (Nat.mul_le_mul_right v.w hw)
  unfold test at *
  rw [mul_add,mul_add] at ok ⊢
  omega

theorem unbounded (ok : valid s v=true) (hp : 1≤p) (hq : 6≤q) (hw : 1≤w)
    (large : s.stop≤p ∨ s.stop≤q ∨ s.stop≤w) : test s v p q w := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,_⟩,h⟩,one⟩,two⟩,three⟩ := ok
  rcases large with e|e|e
  · exact higher h one e hq hw
  · exact higher h two hp e hw
  exact higher h three hp hq e

end E612.Odd.Cross.Strip.Mesh
