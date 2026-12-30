import GladeOrbit
namespace E612.Glade
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B D L x y z R p q w r d k s j I b m : Int}
variable {P Q W X Y Z H G J T S U V F C a e f g h l t v u : Rat}

variable {b' d' m' : Rat}
theorem proration (u0 : 0≤u) (v0 : 0≤v) (sum : u+v=1)
    (ax : a≤u*C) (b : b'≤v*C) : a+b'≤C := by
  have :=congrArg (fun x=>x*C) sum
  grind

theorem combine (d0 : 0≤d') (d1 : 0≤e) (s0 : 0<d'+e)
    (v0 : 0≤v) (v1 : (d'+e)*v=d')
    (mm : 2*m'≥ -(d'+e)) (a : -2*m'*v≤V) :
    0≤V+2*m'+e := by
  have hh : 0≤1-v := by apply Rat.le_of_mul_le_mul_left _ s0;grind
  have :=Rat.mul_le_mul_of_nonneg_right mm hh
  grind

theorem combineHigh (d0 : 0≤e) (m0 : 0≤m') (a : -m'≤V) :
    0≤V+2*m'+e := by grind

theorem apart (a : 0≤V+2*C+e) (b : 0≤W+2*F+u) (m : e+u≤2*G) :
    0≤V+2*C+2*G+2*F+W := by grind

theorem joint (a : -2*C*v≤V) (b : -2*C*(1-v)≤W) : 0≤V+2*C+W := by grind

theorem jointHigh (a : -C≤V) (b : -C≤W) : 0≤V+2*C+W := by grind

structure Parcel where
  beginAt : Int
  endAt : Int
  run : Int
  gap : Int
  line : beginAt + endAt ≤ 2*run

def valid (h : Int) : List Parcel → Prop
  | [] => True
  | g::gs => g.endAt+h+2*g.gap≥0 ∧ valid g.beginAt gs

def amount : List Parcel → Int
  | [] => 0
  | g::gs => g.run+g.gap+amount gs

def firstTag (h : Int) : List Parcel → Int
  | [] => h
  | g::gs => firstTag g.beginAt gs

theorem addUp {l : List Parcel} (h : valid j l) : firstTag j l≤2*amount l+j := by
  induction l generalizing j with
  | nil => simp [amount,firstTag]
  | cons g gs ih =>
    rw [valid] at h
    have := ih h.2
    have := g.line;have := h.1
    rw [amount,firstTag];omega

theorem cycle {l : List Parcel} (h : valid j l) (f : firstTag j l=j) : 0≤amount l := by
  have :=addUp h;omega

end E612.Glade
