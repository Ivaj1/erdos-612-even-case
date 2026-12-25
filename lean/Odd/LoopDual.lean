import Mathlib

/-! A local obstruction to a single polynomial potential. Triples use units
of 1/3. All pair tests are strict, so no convention on a tie in legality is
needed. These are local tests only, not transitions of a finite graph. -/
namespace E612.Odd.Flux.Dual
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

structure Sample where
  x : ℕ
  y : ℕ
  z : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def legal (t : ℕ) (s : Sample) :=
  0 < s.x ∧ 0 < s.y ∧ 0 < s.z ∧ s.x+s.y+s.z=9*t ∧
  0 < s.a ∧ 0 < s.b ∧ 0 < s.c ∧ s.a ≤ 16 ∧ s.b ≤ 16 ∧ s.c ≤ 16 ∧
  s.x*s.b+s.y*s.a < 6*s.a*s.b ∧ s.y*s.c+s.z*s.b < 6*s.b*s.c ∧
  s.z*s.a+s.x*s.c < 6*s.c*s.a

instance (t : ℕ) (s : Sample) : Decidable (legal t s) := by unfold legal; infer_instance

def balance (t : ℕ) (s : Sample) : ℤ := (s.a:ℤ)+s.b+s.c-3*t

/-- Simultaneous value and differential, kept integral for exact evaluation. -/
structure Jet where
  v : ℤ
  d : ℤ

instance : Add Jet := ⟨fun x y => ⟨x.v+y.v,x.d+y.d⟩⟩
instance : Sub Jet := ⟨fun x y => ⟨x.v-y.v,x.d-y.d⟩⟩
instance : Mul Jet := ⟨fun x y => ⟨x.v*y.v,x.d*y.v+x.v*y.d⟩⟩

def features {α : Type} [Add α] [Sub α] [Mul α] (x y z : α) : Fin 7 → α :=
  let V := (x-y)*(y-z)*(z-x)
  let U := x*x+y*y+z*z
  let W := x*y*z
  ![V,V*U,V*U*U,V*U*U*U,V*W,V*U*W,V*W*W]

def cx (t : ℕ) (s : Sample) : Jet := ⟨(s.x:ℤ)-3*t,(s.c:ℤ)-s.b⟩
def cy (t : ℕ) (s : Sample) : Jet := ⟨(s.y:ℤ)-3*t,(s.a:ℤ)-s.c⟩
def cz (t : ℕ) (s : Sample) : Jet := ⟨(s.z:ℤ)-3*t,(s.b:ℤ)-s.a⟩

def moment (t : ℕ) (s : Sample) (j : Fin 7) :=
  (features (cx t s) (cy t s) (cz t s) j).d

def certificate (t : ℕ) (p : Fin 8 → Sample) (w : Fin 8 → ℕ) : Prop :=
  (∀ i, legal t (p i)) ∧ (∑ i, (w i:ℤ)*balance t (p i)) < 0 ∧
    ∀ j, ∑ i, (w i:ℤ)*moment t (p i) j = 0

instance (t : ℕ) (p : Fin 8 → Sample) (w : Fin 8 → ℕ) :
    Decidable (certificate t p w) := by unfold certificate; infer_instance

def inputs8 : Fin 8 → Sample :=
  ![⟨2,18,52,1,8,14⟩,
    ⟨2,21,49,1,10,13⟩,
    ⟨2,26,44,1,10,13⟩,
    ⟨1,20,51,1,12,12⟩,
    ⟨1,33,38,1,13,11⟩,
    ⟨1,1,70,2,5,13⟩,
    ⟨5,22,45,2,9,13⟩,
    ⟨7,14,51,3,6,14⟩]

def weights8 : Fin 8 → ℕ :=
  ![35548872780218743129002660022191426793402809030,
    22178350045812482344874300193279883370387695520,
    294503294372453687588957861446829579054298207570,
    10324236148706794843131807078217197350725531008,
    192288704570835952699638177828099357580179899235,
    186597624050129843944093184910899853614900328,
    83871232565864061439982876337555428352808987440,
    299434109413211084480054994367052171339554123200]

def inputs9 : Fin 8 → Sample :=
  ![⟨2,21,58,1,10,15⟩,
    ⟨1,19,61,1,12,14⟩,
    ⟨2,29,50,1,12,14⟩,
    ⟨1,39,41,1,14,13⟩,
    ⟨1,1,79,3,6,14⟩,
    ⟨6,17,58,3,8,15⟩,
    ⟨8,10,63,4,5,16⟩,
    ⟨12,12,57,5,5,16⟩]

def weights9 : Fin 8 → ℕ :=
  ![37573023272278112515863384518939300701546957650,
    85813037605415465553612128678260343327231349266,
    1074344943654617797670867415466273889256590502000,
    465561671264730676395177108889722033295070422137,
    902697624122124841725798856457356582654858752,
    865166651430133853121076719210244162450751165700,
    118059030924653369074098679997034282567431004000,
    93209756490136885206578984372068455590564275400]

theorem eight : certificate 8 inputs8 weights8 := by decide +kernel
theorem nine : certificate 9 inputs9 weights9 := by decide +kernel

theorem obstruction {t : ℕ} {p : Fin 8 → Sample} {w : Fin 8 → ℕ}
    (h : certificate t p w) (b : Fin 7 → ℝ) :
    ∃ s, legal t s ∧ (balance t s:ℝ) + (∑ j, b j * (moment t s j:ℝ)) < 0 := by
  by_contra! H
  have hi : 0 ≤ ∑ i, (w i:ℝ) * ((balance t (p i):ℝ) +
      ∑ j, b j * (moment t (p i) j:ℝ)) :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (H _ (h.1 i))
  have hn : (∑ i, (w i:ℝ)*(balance t (p i):ℝ)) < 0 := by exact_mod_cast h.2.1
  have hz (j : Fin 7) : (∑ i, (w i:ℝ)*(moment t (p i) j:ℝ)) = 0 := by
    exact_mod_cast h.2.2 j
  simp only [mul_add,sum_add_distrib,mul_sum] at hi
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j =>
    (w i:ℝ)*(b j * (moment t (p i) j:ℝ)))] at hi
  have z (j : Fin 7) : ∑ i, (w i:ℝ)*(b j*(moment t (p i) j:ℝ)) = 0 := by
    simp_rw [mul_left_comm (w _:ℝ) (b j),← mul_sum,hz,mul_zero]
  simp only [z,sum_const_zero,add_zero] at hi
  exact hn.not_ge hi

end E612.Odd.Flux.Dual
