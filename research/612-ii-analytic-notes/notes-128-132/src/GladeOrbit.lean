import GladeDoor
namespace E612.Glade
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B D L x y z R p q w r d k s j I b m : Int}
variable {P Q W X Y Z H G J T S U V F C a e f g h l t v u : Rat}

structure Curve where
  θ : Rat
  C : Rat
  A : Rat → Rat
  M : Rat → Rat

def Curve.next (c : Curve) (x : Rat) := c.C+c.A x-c.M x

structure Pt where
  d : Rat
  H : Rat
  paid : Rat

def Pt.need (p : Pt) (c : Curve) := p.H + c.θ*p.paid - c.A p.d
def Pt.debt (p : Pt) (c : Curve) := c.θ*p.paid-c.M p.d
def carries (c : Curve) (p q : Pt) :=
   p.need c≤q.need c ∧ p.debt c≤q.debt c

variable {c : Curve} {p₀ p₁ p₂ : Pt}
theorem localStep (dh : p₀.H-p₁.H-c.θ*(p₁.paid-p₀.paid) ≤ c.A p₀.d - c.A p₁.d)
    (dm : -c.θ*(p₁.paid-p₀.paid) ≤ c.M p₀.d - c.M p₁.d) : carries c p₀ p₁ := by
  unfold carries Pt.need Pt.debt;grind

theorem along (x : carries c p₀ p₁) (y : carries c p₁ p₂) : carries c p₀ p₂ :=
   ⟨Rat.le_trans x.1 y.1,Rat.le_trans x.2 y.2⟩

theorem backwards (a : t=37 ∨ t=51) (x : 0≤X) (g : 16*X≤37*e)
    (h : H≤37*e-11*X)
    (b : 37*G≤16*t*X)
    (d : 37*F≤(407+16*(t-37))*X) :
    G≤t*e ∧ F+H≤t*e := by
  rcases a with rfl|rfl <;> grind

theorem deposit (a : 0<c.θ) (b : 0≤c.M p₂.d) (v : p₂.paid<0)
    (initial : c.C≤p₀.need c)
    (u : carries c p₀ p₁) (z : carries c p₁ p₂) : c.next p₁.d<p₁.H := by
  have := Rat.mul_lt_mul_of_pos_left v a
  have f:=u.1;have t:=z.2
  unfold Pt.need Pt.debt at *
  unfold Curve.next;grind

structure Track where
  start : Pt
  finish : Pt
  onPath : Pt → Prop
  first : onPath start
  last : onPath finish

def above (s : Track) (K : Rat → Rat) := ∀ p, s.onPath p → K p.d≤p.H

def stage (s : Track) (K : Rat → Rat) (c : Curve) :=
  above s K → 0<c.θ ∧ 0≤c.M s.finish.d ∧ c.C≤s.start.need c ∧
    ∀ p, s.onPath p → carries c s.start p ∧ carries c p s.finish

theorem lift {s : Track} {K : Rat → Rat} (bad : s.finish.paid<0)
    (h : above s K) (a : stage s K c) : above s c.next := by
  obtain ⟨g,v,j,u⟩:=a h
  intro p f
  exact Rat.le_of_lt (deposit g v bad j (u p f).1 (u p f).2)

def climb (s : Track) (K : Rat → Rat) : List Curve → Prop
  | [] => True
  | c::cs => stage s K c ∧ climb s c.next cs

def height (K : Rat → Rat) : List Curve → (Rat → Rat)
  | [] => K
  | c::cs => height c.next cs

theorem iterate {s : Track} {K : Rat → Rat} {cs : List Curve}
    (bad : s.finish.paid<0) (h : above s K) (a : climb s K cs) :
    above s (height K cs) := by
  induction cs generalizing K with
  | nil => exact h
  | cons c cs ih => rw [climb] at a; exact ih (lift bad h a.1) a.2

theorem transport {s : Track} {K : Rat → Rat} {cs : List Curve}
    (h : above s K) (a : climb s K cs)
    (test : ∀ p, s.onPath p → 125<2*(height K cs p.d+5*p.d))
    (loss : s.finish.paid<0 → ∃ p, s.onPath p ∧ 2*(p.H+5*p.d)≤125) :
    0≤s.finish.paid := by
  by_cases bad : s.finish.paid<0
  case neg => grind
  obtain ⟨p,u,v⟩:=loss bad
  have := iterate bad h a p u
  have := test p u
  grind

end E612.Glade
