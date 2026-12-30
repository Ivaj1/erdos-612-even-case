import GladeAngle
namespace E612.Glade
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B D L x y z R p q w r d k s j I b m : Int}
variable {P Q W X Y Z H G J T S U V F C a e f g h l t v u : Rat}

def gate (r A B : Int) :=
  min (14*r-26-A-B) (min (27*r-36-2*A-B) ((27*r-82-A-2*B)/2))
def near (r A B : Int) : Prop := 67*r+5≤5*(A+B)
def sector (r A B : Int) : Prop := A+B≤14*r-9 ∧ 2*A+B≤27*r-9 ∧ A+2*B≤27*r-9

theorem outside (o : ¬sector r x L) (i : x=R+q-w) (k : L=z+p-q) (qq : 7≤q) (ww : 1≤w) :
    gate r R z ≤ p-w-18 ∨ gate r R z ≤ p+q-2*w-28 ∨
    gate r R z ≤ p+2*q+2*w-57 := by
  unfold gate
  unfold sector at o
  omega

theorem breadth (a : near r R z) (k : x=R+q-w) (qq : 7≤q) :
    67*r≤5*(x+z) ∨ 9≤w := by unfold near at a;omega

theorem fee (qq : 7≤Q) (ww : 1≤W) (xx : 0≤X) (gg : g≤2)
    (ht : Q*t=13) (xy : t≤2-g) (zw : Z≤W*(2-t))
    (wide : 67/5≤X+Z ∨ 9≤W)
    (a : l≤P-W-18 ∨ l≤P+Q-2*W-28 ∨ l≤P+2*Q+2*W-57) :
    l≤P+2*Q+2*W-57+X*(2-g) := by
  have := Rat.mul_nonneg xx (show 0≤2-g by grind)
  rcases wide with h|h
  · have := angle (by grind) ht ww xx xy zw h;grind
  grind

theorem cap (hr : 390≤r) (hb : 1≤B) :
    gate r A B≤max 0 (27*r-32-2*A-B) ∧
    2*(A-B)+2*gate r A B≤(3*r-1)*10 := by
  unfold gate;omega

def core (r x L : Int) :=
  67*(2*x+L+max 0 (L-r))+24*(min (14*r) (max (x+14*L) (2*x+L-13*r))-14*r)

theorem rail (hr : 390≤r) (hb : 1≤B) (e : B≤A) (s : sector r A B)
    (j0 : j≤7) (old : 14*r-58+j≤A+B ∨ 27*r-64+j≤2*A+B ∨ 27*r-103+2*j≤A+2*B)
    (new : near r A B → j+gate r A B≤10) :
    1809*r-3886-400*(7-j)≤core r A B := by
  unfold core
  unfold sector at s
  unfold near gate at new
  by_cases u : 67*r+5≤5*(A+B)
  · have := new u;omega
  rcases old with a|a|a <;> omega

theorem credit (hr : 390≤r) (y0 : 1≤L) (a : j≤7)
    (s : 1809*r-3886-400*(7-j)≤k+1675*I)
    (m0 : k≤67*(2*x+L+max 0 (L-r)))
    (m1 : 1147*20615*k≤51925*p+223320*20615*r)
    (m2 : 51*20615*k≤1675*q+24790*20615*r) :
    2*20615*(35659*r-216000)≤1000*(2*p+37*20615*(2*I-j)) ∧
    2*20615*(1007*r-25*297)≤25*(2*q+51*20615*(2*I-j)) ∧
    2*(3996*r-21600-216*(x-L))≤80*(2*x+13*L)+3700*(2*I-j) := by
  omega

end E612.Glade
