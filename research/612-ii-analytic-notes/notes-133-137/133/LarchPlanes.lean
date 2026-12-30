import LarchBump
namespace E612.Larch
set_option maxHeartbeats 21000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}

def face (r x L : Int) : Prop :=
    2*x≤12*L+12*r-36 ∨ 4*x≤11*L+33*r-22 ∨ 6*x≤10*L+50*r-10

def broad (r x L : Int) : Prop :=
    12*r+1<x+L → x≤11*(r-1) ∨ x+L≤13*r-39 ∧ x≤6*(r-3+L)

theorem small (hr : 300≤r) (hl : 1≤L) (x0 : x≤12*r) (i : X=core r x L) :
    X ≤26*(67*(2*x+L+max 0 (L-r))+1152) ∧
    (2*x≥9*r+24*L → X ≤26*67*(2*x+L+max 0 (L-r))) ∧
    X ≤26*(67*(2*x+L+max 0 (L-r))+1152+24*(x+14*L-14*r-13)) ∧
    (2*x≥9*r+24*L →
     X ≤26*(67*(2*x+L+max 0 (L-r))+24*(x+14*L-14*r-13))) := by
  have j:=matchLow hr x0 hl
  have v : pocket r x L≤26*72 ∧ (2*x≥9*r+24*L → pocket r x L=0) := by
    unfold pocket angle;omega
  have : cap r x L≤14*r+13 ∧ cap r x L≤x+14*L := by omega
  unfold core linear at i;omega

theorem arm (b : B=bump r x L) :
    0≤B ∧ (228*(5*x-60*L-18*r+180)≤B ∨ 1860*(x-6*L-6*r+18)≤B ∨
      589*(5*x-33*r-5)≤B) := by unfold bump at b;omega

theorem plane37 (hr : 300≤r) (hl : 1≤L) (x0 : x≤12*r) (x1 : x+L≤13*r)
    (f : face r x L) (b : broad r x L) :
    1000*(26*1675*pr r x L 12 + 20615*37*(26*1809*r-core r x L)) ≥
      20615*26*1675*(35659*r+22500) := by
  have v:=small hr hl x0 rfl
  have e:=(arm (r:=r) (x:=x) (L:=L) rfl).1
  unfold pr phi
  by_cases a : r≤L
  · have : cut r x L≤r := by unfold cut;omega
    have : max 0 (L-r)=L-r := by omega
    by_cases z : 12*r+1<x+L
    · have : cut r x L=x+L-12*r-1 := by unfold cut;omega
      rcases b z with g|g <;> omega
    have : cut r x L=0 := by unfold cut;omega
    omega
  have : max 0 (L-r)=0 := by omega
  by_cases h : 12*r+1<x+L
  · have : cut r x L=x+L-12*r-1 := by unfold cut;omega
    rcases b h with a|a <;> omega
  have : cut r x L=0 := by unfold cut;omega
  have g:=(arm (r:=r) (x:=x) (L:=L) rfl).2
  rcases g with g|g|g <;> rcases f with f|f|f <;> omega

theorem plane51 (hr : 300≤r) (hl : 1≤L) (x0 : x≤12*r) (x1 : x+L≤13*r)
    (f : face r x L) (b : broad r x L) :
    1000*(26*1675*pr r x L 5 + 20615*51*(26*1809*r-core r x L)) ≥
      20615*26*1675*(40280*r+19500) := by
  have v:=small hr hl x0 rfl
  have e:=(arm (r:=r) (x:=x) (L:=L) rfl).1
  unfold pr phi
  by_cases a : r≤L
  · have : cut r x L≤r := by unfold cut;omega
    have : max 0 (L-r)=L-r := by omega
    by_cases z : 12*r+1<x+L
    · have : cut r x L=x+L-12*r-1 := by unfold cut;omega
      rcases b z with g|g <;> omega
    have : cut r x L=0 := by unfold cut;omega
    omega
  have : max 0 (L-r)=0 := by omega
  by_cases h : 12*r+1<x+L
  · have : cut r x L=x+L-12*r-1 := by unfold cut;omega
    rcases b h with a|a <;> omega
  have : cut r x L=0 := by unfold cut;omega
  have g:=(arm (r:=r) (x:=x) (L:=L) rfl).2
  rcases g with g|g|g <;> rcases f with f|f|f <;> omega

end E612.Larch
