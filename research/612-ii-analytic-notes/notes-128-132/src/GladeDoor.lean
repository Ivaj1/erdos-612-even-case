import GladeGate
namespace E612.Glade
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B D L x y z R p q w r d k s j I b m : Int}
variable {P Q W X Y Z H G J T S U V F C a e f g h l t v u : Rat}

variable {b' : Rat}

def fee37 : Rat := 35659/1000-216/390
def fee51 : Rat := 1007/25-297/390
def first (d : Rat) := 999/25-216/390-54/25*d
def bandCost (t : Rat) := if t=37 then fee37 else fee51
def adjust (t : Rat) := if t=37 then 3 else 4
def firstPay (t d K : Rat) :=
   max (bandCost t) (t/37*first d + (1-2*t/185)*max K ((fee37-first d)*5/3))
def latePay (t d : Rat) :=
   bandCost t + adjust t*max 0 (17/2-d-18/390)

theorem toll (m : t=37 ∨ t=51) (v : u≤H)
    (a : fee37≤H+37*b') (b : fee51≤H+51*b') (c : first X≤2/5*H+37*b') :
    firstPay t X u ≤ H+t*b' := by
  unfold firstPay bandCost
  rcases m with rfl|rfl <;> simp only [Rat.max_def] <;> grind

theorem terminal (m : t=37 ∨ t=51) (a : fee37+3*max 0 (17/2-X-18/390)≤H+37*b')
    (b : fee51+4*max 0 (17/2-X-18/390)≤H+51*b') :
    latePay t X≤H+t*b' := by
  unfold latePay bandCost adjust
  rcases m with rfl|rfl <;> simp <;> grind

theorem neutralOnly (hr : 390≤r) (sg : B≤A) (i : 0≤I) (h : j≤7) (lo : 0≤m)
    (tag : 2≤j → 3*r-1≤A-B) (bound : A-B≤60*I+60+2*m)
    (neutral : I=0 → m=0 → A+B≤13*r)
    (old : 14*r-58+j≤A+B ∨ 27*r-64+j≤2*A+B ∨ 27*r-103+2*j≤A+2*B) :
    j≤2*I+m := by
  omega

theorem reset (hr : 390≤r) (h : j≤7)
    (lo : 2*x≤15*r) (i : 0≤I) (l : 17*r<2*(R-z))
    (book : R≤x+k) (z0 : 1≤z) (limit : 2*(R+z)≤28*r)
    (phi : 20615*(2*R+13*z)-2945*12*max 0 (R+z-12*r-1)≤p)
    (second : p≤q) :
    2*20615*(35659*r-216000)≤1000*(2*p+37*20615*(2*(I+k)-j)) ∧
    2*20615*(1007*r-25*297)≤25*(2*q+51*20615*(2*(I+k)-j)) := by
  omega

end E612.Glade
