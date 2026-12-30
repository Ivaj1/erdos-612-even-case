import Std
namespace E612.Larch
set_option maxHeartbeats 21000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}

def mark (r A B : Int) : Prop := A+B≤14*r-9 ∧ 2*A+B≤27*r-9 ∧ A+2*B≤27*r-9
def near (r A B : Int) : Prop := 67*r+5≤5*(A+B)
def tax (r A B : Int) := min (14*r-26-A-B)
  (min (27*r-36-2*A-B) ((27*r-82-A-2*B)/2))

def cap (r x L : Int) := min (14*r+13) (max (x+14*L) (2*x+L-13*r+52))
def angle (r x L : Int) := max (26*(x-12*L)) (17*(3*x-11*L)-25*(15*r+4))
def pocket (r x L : Int) := min (26*72) (max 0 (117*r-angle r x L))
def linear (r x L : Int) := 67*(2*x+L+max 0 (L-r))+24*(cap r x L-(14*r+13))
def core (r x L : Int) := 26*linear r x L+16*pocket r x L

theorem shape (hr : 300≤r) (hb : 1≤B) (u : mark r A B) :
    tax r A B ≤ max 0 (27*r-32-2*A-B) ∧
    2*(A-B)+2*tax r A B≤(3*r-1)*10 ∧
    (3≤B → 2*(A-B)+2*min 4 (tax r A B)≤(3*r-1)*9) := by
  unfold mark at u;unfold tax;omega

theorem rail (hr : 300≤r) (hb : 1≤B) (e : B≤A) (s : mark r A B)
    (j0 : j≤7) (old : 14*r-58+j≤A+B ∨ 27*r-64+j≤2*A+B ∨ 27*r-103+2*j≤A+2*B)
    (new : near r A B → j+tax r A B≤10)
    (more : near r A B → 3≤B → j+min 4 (tax r A B)≤9) :
    26*(1809*r-2613-804*(7-j))≤core r A B := by
  unfold core linear cap pocket angle
  unfold mark at s
  unfold near tax at new more
  by_cases u : 67*r+5≤5*(A+B)
  · have a:=new u;have v:=more u
    rcases old with t|t|t <;> omega
  rcases old with a|a|a <;> omega

theorem matchLow (hr : 300≤r) (a : x≤12*r) (hl : 1≤L) :
    cap r x L=min (14*r+13) (x+14*L) := by unfold cap;omega

end E612.Larch
