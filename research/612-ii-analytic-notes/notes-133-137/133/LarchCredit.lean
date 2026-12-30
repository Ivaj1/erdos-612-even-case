import LarchPlanes
namespace E612.Larch
set_option maxHeartbeats 21000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l a b A B m v g h e f c Y Z D K M N S I T d n o : Int}


theorem credit (hr : 300≤r) (y0 : 1≤L) (a : j≤7)
    (s : 26*(1809*r-2613-804*(7-j))≤k+26*1675*I)
    (m0 : k≤26*(67*(2*x+L+max 0 (L-r))+1152))
    (m1 : 1000*(26*1675*p+20615*37*(26*1809*r-k)) ≥ 20615*26*1675*(35659*r+22500))
    (m2 : 1000*(26*1675*q+20615*51*(26*1809*r-k)) ≥ 20615*26*1675*(40280*r+19500)) :
    2*20615*(35659*r-165000)≤1000*(2*p+37*20615*(2*I-j)) ∧
    2*20615*(1007*r-25*239)≤25*(2*q+51*20615*(2*I-j)) ∧
    2*(3996*r-21300-216*(x-L))≤80*(2*x+13*L)+3700*(2*I-j) := by
  omega

theorem early (hr : 300≤r) (a : j≤7)
    (s : 26*(1809*r-2613-804*(7-j))≤k+26*1675*I)
    (m0 : k≤26*(67*(2*x+L+max 0 (L-r))+1152)) (x0 : x≤12*r) (x1 : x+L≤13*r) :
    4*r≤37*(2*I-j) := by omega

theorem reset (hr : 300≤r) (h : j≤7)
    (lo : 2*x≤15*r) (i : 0≤I) (l : 17*r<2*(R-z))
    (book : R≤x+k) (z0 : 1≤z) (limit : 2*(R+z)≤28*r)
    (phi : 20615*(2*R+13*z)-2945*12*max 0 (R+z-12*r-1)≤p)
    (second : p≤q) :
    2*20615*(35659*r-165000)≤1000*(2*p+37*20615*(2*(I+k)-j)) ∧
    2*20615*(1007*r-25*239)≤25*(2*q+51*20615*(2*(I+k)-j)) := by
  omega

variable {H X u t b' : Rat}

def fee37 : Rat := 35659/1000-165/300
def fee51 : Rat := 1007/25-239/300
def first (d : Rat) := 999/25-213/300-54/25*d
def bandCost (t : Rat) := if t=37 then fee37 else fee51
def adjust (t : Rat) := if t=37 then 3 else 4
def firstPay (t d K : Rat) :=
   max (bandCost t) (t/37*first d + (1-2*t/185)*max K ((fee37-first d)*5/3))
def latePay (t d : Rat) :=
   bandCost t + adjust t*max 0 (17/2-d-18/300)

theorem toll (m : t=37 ∨ t=51) (v : u≤H)
    (a : fee37≤H+37*b') (b : fee51≤H+51*b') (c : first X≤2/5*H+37*b') :
    firstPay t X u ≤ H+t*b' := by
  unfold firstPay bandCost
  rcases m with rfl|rfl <;> simp only [Rat.max_def] <;> grind

theorem terminal (m : t=37 ∨ t=51) (a : fee37+3*max 0 (17/2-X-18/300)≤H+37*b')
    (b : fee51+4*max 0 (17/2-X-18/300)≤H+51*b') :
    latePay t X≤H+t*b' := by
  unfold latePay bandCost adjust
  rcases m with rfl|rfl <;> simp <;> grind

end E612.Larch
