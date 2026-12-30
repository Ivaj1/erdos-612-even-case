import DoveGate
namespace E612.Dove
variable {A B D L x y z R p q w r d k s j I b m : Int}
variable {P Q W X Y Z H G J T S U V F C a e f g h l t v u : Rat}

theorem credit (hr : 360≤r) (y0 : 1≤L) (a : j≤7)
    (s : 1809*r-3082-804*(7-j)≤k+1675*I)
    (m0 : k≤67*(2*x+L+max 0 (L-r)))
    (m1 : 1147*20615*k≤51925*p+223320*20615*r)
    (m2 : 51*20615*k≤1675*q+24790*20615*r) :
    2*20615*(35659*r-198000)≤1000*(2*p+37*20615*(2*I-j)) ∧
    2*20615*(1007*r-25*273)≤25*(2*q+51*20615*(2*I-j)) ∧
    2*(3996*r-19800-216*(x-L))≤80*(2*x+13*L)+3700*(2*I-j) := by
  omega

theorem early (hr : 360≤r) (a : j≤7)
    (s : 1809*r-3082-804*(7-j)≤k+1675*I)
    (m0 : k≤67*(2*x+L+max 0 (L-r))) (x0 : x≤12*r) (x1 : x+L≤13*r) :
    4*r≤37*(2*I-j) := by omega

theorem reset (hr : 360≤r) (h : j≤7)
    (lo : 2*x≤15*r) (i : 0≤I) (l : 17*r<2*(R-z))
    (book : R≤x+k) (z0 : 1≤z) (limit : 2*(R+z)≤28*r)
    (phi : 20615*(2*R+13*z)-2945*12*max 0 (R+z-12*r-1)≤p)
    (second : p≤q) :
    2*20615*(35659*r-198000)≤1000*(2*p+37*20615*(2*(I+k)-j)) ∧
    2*20615*(1007*r-25*273)≤25*(2*q+51*20615*(2*(I+k)-j)) := by
  omega

variable {b' : Rat}

def fee37 : Rat := 35659/1000-198/360
def fee51 : Rat := 1007/25-273/360
def first (d : Rat) := 999/25-198/360-54/25*d
def bandCost (t : Rat) := if t=37 then fee37 else fee51
def adjust (t : Rat) := if t=37 then 3 else 4
def firstPay (t d K : Rat) :=
   max (bandCost t) (t/37*first d + (1-2*t/185)*max K ((fee37-first d)*5/3))
def latePay (t d : Rat) :=
   bandCost t + adjust t*max 0 (17/2-d-18/360)

theorem toll (m : t=37 ∨ t=51) (v : u≤H)
    (a : fee37≤H+37*b') (b : fee51≤H+51*b') (c : first X≤2/5*H+37*b') :
    firstPay t X u ≤ H+t*b' := by
  unfold firstPay bandCost
  rcases m with rfl|rfl <;> simp only [Rat.max_def] <;> grind

theorem terminal (m : t=37 ∨ t=51) (a : fee37+3*max 0 (17/2-X-18/360)≤H+37*b')
    (b : fee51+4*max 0 (17/2-X-18/360)≤H+51*b') :
    latePay t X≤H+t*b' := by
  unfold latePay bandCost adjust
  rcases m with rfl|rfl <;> simp <;> grind

end E612.Dove
