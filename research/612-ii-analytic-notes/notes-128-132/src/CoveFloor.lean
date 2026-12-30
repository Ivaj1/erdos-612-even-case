import CoveSize
namespace E612.Cove
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}

def reach (r x L : Int) := 21*r-23-2*(x+L)
def coat (r x L : Int) := max 0 (min (600*(x-L)-3030*(r-1)) (155*(2*x-9*(r-2+L))))
def ridge (r x L : Int) := max 0 (4*(x+L)-39*r+6)
def height (r x L : Int) := 1000*(x+5*L)+coat r x L-150*ridge r x L
def roof (r x L : Int) := max 0 (max (20*(r-2)*reach r x L)
        (22*(r-3)*reach r x L-(r-13)*(3*r-40)))
def lower (r x L : Int) := 22*(r-3)*reach r x L-(r-13)*(3*r-40)
def offset (r x L : Int) := height r x L-13650*(r-1)-max 0 (5050*(r-1)-1000*(x-L))

theorem floor (s : Gate r L x y z R p q w) (n : p+q+w≤21) (l : L≤x) :
    0≤11*(3*r-1)*offset r x L + 1500*roof r x L - 220000*(x-L) := by
  obtain ⟨S,X,Y,_⟩:=size s n
  have a:=s.hr; have b:=s.hl
  have t : 0≤33*offset r x L + 1500*(22*reach r x L-(3*r-40)) ∧
      0≤11*119*offset r x L+1500*(22*37*reach r x L-27*(3*r-40))-220000*(x-L) := by
    unfold offset height ridge coat reach
    rcases Y with Y|Y <;> omega
  have F:=Int.mul_nonneg (show 0≤r-40 by omega) t.1
  have c : lower r x L≤roof r x L := by unfold lower roof;omega
  unfold lower at c
  have g:=t.2;clear t
  grind

theorem base (s : Gate r L x y z R p q w) (n : p+q+w≤21) :
    440*(x-L)≤3*roof r x L := by
  obtain ⟨S,X,_,_⟩:=size s n
  have :=s.hr;have :=s.hl
  have h: 0≤(r-40)*(reach r x L) := Int.mul_nonneg (by omega) (by unfold reach;omega)
  have g : 20*(r-2)*reach r x L≤roof r x L := by unfold roof;omega
  have a : 20*38*reach r x L≤roof r x L := by grind
  unfold reach at a;omega

theorem cap (hr : 40≤r) :
    roof r x L≤22*(r-1)*max 0 (reach r x L) := by
  have h:=Int.mul_nonneg (show 0≤r-13 by omega) (show 0≤3*r-40 by omega)
  have i:=Int.mul_nonneg (show 0≤r-2 by omega) (show 0≤max 0 (reach r x L)-reach r x L by omega)
  have j:=Int.mul_nonneg (show 0≤r-3 by omega) (show 0≤max 0 (reach r x L)-reach r x L by omega)
  have a:=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤max 0 (reach r x L) by omega)
  have b:=Int.mul_nonneg (show 0≤2*r+18 by omega) (show 0≤max 0 (reach r x L) by omega)
  unfold roof
  have t : 0≤max 0 (reach r x L) := by omega
  grind
end E612.Cove
