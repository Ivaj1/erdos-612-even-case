import DoveAngle
namespace E612.Dove
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r t p q w x y z b u g i n k R H P W D A L E F M V J C B a s d j m v l o : Int}
variable {e g' P' Q' W' X Y Z C' α β τ d' v' k' j' : Rat}

def mark (r A B : Int) : Prop := A+B≤14*r-9 ∧ 2*A+B≤27*r-9 ∧ A+2*B≤27*r-9
def near (r A B : Int) : Prop := 67*r+5≤5*(A+B)
def tax (r A B : Int) := min (if A+B≤14*r-24 then max 3 (14*r-26-A-B) else 14*r-26-A-B)
  (min (27*r-36-2*A-B) ((27*r-82-A-2*B)/2))

theorem mode (j : Glade.gate r A B < tax r A B) :
    tax r A B≤3 ∧ 14*r-28≤A+B ∧ A+B≤14*r-24 := by
  unfold tax Glade.gate at *
  by_cases t : A+B≤14*r-24
  · rw [ite_eq_left t] at *;omega
  rw [ite_eq_right t] at j;omega

theorem shape (hr : 360≤r) (hb : 1≤B) (u : mark r A B) :
    tax r A B ≤ max 0 (27*r-32-2*A-B) ∧
    2*(A-B)+2*tax r A B≤(3*r-1)*10 ∧
    (3≤B → 2*(A-B)+2*min 4 (tax r A B)≤(3*r-1)*9) := by
  unfold mark at u;unfold tax;split <;> omega

theorem casesOfOuter (o : ¬mark r x L) (i : x=A+q-w) (k : L=B+p-q)
    (qq : 7≤q) (ww : 1≤w) (j : Glade.gate r A B < tax r A B) :
    tax r A B≤p+q-2*w-28 ∨ tax r A B≤p+2*q+2*w-57 ∨
    (16≤p-w ∧ p-w≤20 ∧ 2*q+3*w≤43) ∨ 3≤p-w-18 := by
  obtain ⟨e,f,g⟩:=mode j;unfold mark at o
  unfold tax at e ⊢
  rw [ite_eq_left g] at e ⊢;omega

def core (r x L : Int) :=
  67*(2*x+L+max 0 (L-r))+24*(min (14*r) (max (x+14*L) (2*x+L-13*r+24))-14*r)

theorem rail (hr : 360≤r) (hb : 1≤B) (e : B≤A) (s : mark r A B)
    (j0 : j≤7) (old : 14*r-58+j≤A+B ∨ 27*r-64+j≤2*A+B ∨ 27*r-103+2*j≤A+2*B)
    (new : near r A B → j+tax r A B≤10)
    (more : near r A B → 3≤B → j+min 4 (tax r A B)≤9) :
    1809*r-3082-804*(7-j)≤core r A B := by
  unfold core
  unfold mark at s
  unfold near tax at new more
  by_cases u : 67*r+5≤5*(A+B)
  · have a:=new u;have v:=more u
    split at a <;> omega
  rcases old with a|a|a <;> omega

theorem matchLow (hr : 360≤r) (a : x≤12*r) :
    core r x L=Glade.core r x L ∨ L<0 := by unfold core Glade.core; omega
end E612.Dove
