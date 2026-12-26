import Odd.AtlasCode
/-! Oriented triangles with rational coordinates and heights. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 3200000
structure V where
  x : ℚ
  z : ℚ
  h : ℚ

def loc (x z : ℚ) : V := ⟨x,z,0⟩
def turn (a b p : V) := (b.x-a.x)*(p.z-a.z)-(b.z-a.z)*(p.x-a.x)
def mix (p q : V) (u : ℚ) := loc (arc p.x q.x u) (arc p.z q.z u)
def inside (p : V) := 0 ≤ p.z ∧ p.z ≤ p.x ∧ p.x+p.z ≤ 80
def deep (p : V) := 0 < p.z ∧ p.z < p.x ∧ p.x+p.z < 80
structure T where
  a : V
  b : V
  c : V

variable {a b c p q : V}
theorem flip_side (a b p : V) : turn b a p = -turn a b p := by unfold turn; ring
theorem turn_mix (a b p q : V) (u : ℚ) :
    turn a b (mix p q u) = arc (turn a b p) (turn a b q) u := by
  simp only [turn,mix,loc,arc];ring

namespace T
def D (f : T) := turn f.a f.b f.c
def x (f : T) := (f.b.h-f.a.h)*(f.c.z-f.a.z)-(f.b.z-f.a.z)*(f.c.h-f.a.h)
def z (f : T) := (f.b.x-f.a.x)*(f.c.h-f.a.h)-(f.b.h-f.a.h)*(f.c.x-f.a.x)
def pos (f : T) := 0 < f.D
def has (f : T) (p : V) := 0 ≤ turn f.a f.b p ∧ 0 ≤ turn f.b f.c p ∧ 0 ≤ turn f.c f.a p
def core (f : T) (p : V) := 0 < turn f.a f.b p ∧ 0 < turn f.b f.c p ∧ 0 < turn f.c f.a p
instance (f : T) (p : V) : Decidable (core f p) := by unfold core;infer_instance
def α (f : T) (p : V) := turn f.b f.c p / f.D
def β (f : T) (p : V) := turn f.c f.a p / f.D
def γ (f : T) (p : V) := turn f.a f.b p / f.D
def atP (f : T) (p : V) := f.α p*f.a.h + f.β p*f.b.h + f.γ p*f.c.h
def rot (f : T) : T := ⟨f.b,f.c,f.a⟩
variable {f : T}
theorem rotD (f : T) : f.rot.D=f.D := by simp only [rot,D,turn];ring
theorem rotP (f : T) (p : V) : f.rot.atP p=f.atP p := by
  unfold atP α β γ
  rw [rotD];simp only [rot];ring
theorem tangent (hf : f.pos) (p q : V) :
    f.atP q - f.atP p = (f.x/f.D)*(q.x-p.x)+(f.z/f.D)*(q.z-p.z) := by
  have hn := ne_of_gt hf
  unfold atP α β γ
  field_simp
  simp only [turn,x,z];ring

structure Bary (f : T) (p : V) : Prop where
  a : 0 ≤ f.α p
  b : 0 ≤ f.β p
  c : 0 ≤ f.γ p
  sum : f.α p + f.β p + f.γ p = 1
  X : f.α p*f.a.x + f.β p*f.b.x + f.γ p*f.c.x = p.x
  Z : f.α p*f.a.z + f.β p*f.b.z + f.γ p*f.c.z = p.z

theorem coords (hf : f.pos) (hp : f.has p) : Bary f p := by
  have hn := ne_of_gt hf
  refine ⟨div_nonneg hp.2.1 hf.le,div_nonneg hp.2.2 hf.le,div_nonneg hp.1 hf.le,?_,?_,?_⟩ <;>
    unfold α β γ <;> field_simp <;> simp only [D,turn] <;> ring

theorem in_bounds (hf : f.pos) (hp : f.has p)
    (a : inside f.a) (b : inside f.b) (c : inside f.c) : inside p := by
  have r := coords hf hp
  unfold inside at *
  refine ⟨?_,?_,?_⟩
  · rw [←r.Z]
    exact add_nonneg (add_nonneg (mul_nonneg r.a a.1) (mul_nonneg r.b b.1)) (mul_nonneg r.c c.1)
  · rw [←r.Z,←r.X]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left a.2.1 r.a)
      (mul_le_mul_of_nonneg_left b.2.1 r.b)) (mul_le_mul_of_nonneg_left c.2.1 r.c)
  · linarith only [r.sum,r.X,r.Z,mul_le_mul_of_nonneg_left a.2.2 r.a,
      mul_le_mul_of_nonneg_left b.2.2 r.b,mul_le_mul_of_nonneg_left c.2.2 r.c]

def sideValue (a b p : V) :=
  if a.x=b.x then a.h+(b.h-a.h)*(p.z-a.z)/(b.z-a.z)
  else a.h+(b.h-a.h)*(p.x-a.x)/(b.x-a.x)

theorem side_calc {x y u v g k i j : ℚ} (e : x≠y)
    (r : i+j=1) (s : i*x+j*y=u) (t : i*g+j*k=v) :
    g+(k-g)*(u-x)/(y-x)=v := by
  rw [←s,←t,show i=1-j by linarith]
  field_simp [sub_ne_zero.mpr e.symm];ring

theorem side_eq (hf : f.pos) (hp : turn f.a f.b p=0) :
    sideValue f.a f.b p=f.atP p := by
  have hn := ne_of_gt hf
  have n : f.γ p = 0 := by simp [γ,hp]
  have s : f.α p+f.β p=1 := by
    have e : f.α p+f.β p+f.γ p=1 := by
      unfold α β γ;field_simp;simp only [D,turn];ring
    simpa [n] using e
  have X : f.α p*f.a.x+f.β p*f.b.x+f.γ p*f.c.x=p.x := by
    unfold α β γ;field_simp;simp only [D,turn];ring
  have Z : f.α p*f.a.z+f.β p*f.b.z+f.γ p*f.c.z=p.z := by
    unfold α β γ;field_simp;simp only [D,turn];ring
  simp only [sideValue,atP,n,zero_mul,add_zero] at X Z ⊢
  split
  next e =>
    have h : f.a.z≠f.b.z := by
      intro z
      exact hn (by simp [D,turn,e,z])
    exact side_calc h s Z rfl
  next e => exact side_calc e s X rfl

theorem side_symm (a b p : V) (h : a.x≠b.x ∨ a.z≠b.z) :
    sideValue a b p = sideValue b a p := by
  unfold sideValue
  by_cases e : a.x=b.x
  · rw [ite_eq_left e,ite_eq_left e.symm]
    have z := h.resolve_left (not_not.mpr e)
    field_simp [sub_ne_zero.mpr z, sub_ne_zero.mpr z.symm];ring
  · rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
    field_simp [sub_ne_zero.mpr e,sub_ne_zero.mpr (Ne.symm e)];ring
end T
end E612.Odd.Cross.Strip.Mesh
