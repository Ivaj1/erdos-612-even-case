import JuncoEdge
namespace E612.Junco
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {r p q w k h l x y z a b u v : Int}

def bill (r k q y : Int) := max 0 (y-(2*r-k)*q)
def covered (r p q w x y z k h l : Int) :=
   k≤r ∧ l≤r ∧ h≤2*r ∧ x+bill r k q y≤p*k ∧ z+bill r l q y≤w*l ∧
     y+bill r h p x+bill r h w z≤q*h

theorem small (e : atMost r p x k) (d : x≤r*p) : k≤r := by
  have a:=e.1;have b:=e.2.2.2.2
  apply Classical.byContradiction;intro m
  have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤k-r-1 by omega)
  grind

theorem three (e : atMost r p x k) (f : atMost r q y h) (g : atMost r w z l)
    (a : x≤r*p) (b : z≤r*w)
    (s : q*x+p*y+pad p q≤2*r*p*q ∧ q*(z+w-1)+w*y≤2*r*w*q ∨
         q*(x+p-1)+p*y≤2*r*p*q ∧ q*z+w*y+pad w q≤2*r*w*q) :
    covered r p q w x y z k h l := by
  have f0:=f.2.2.2.1
  have e0:=e.2.2.2.1
  have g0:=g.2.2.2.1
  refine ⟨small e a,small g b,?_⟩
  unfold bill
  rcases s with ⟨c,d⟩|⟨c,d⟩
  · have :=payment e f (weak e f c)
    have i:=strong g f d
    have :=quiet g i;have :=quiet f (show h+l≤2*r by omega)
    omega
  · have :=payment g f (weak g f d)
    have i:=strong e f c
    have :=quiet e i;have :=quiet f (show h+k≤2*r by omega)
    omega

theorem trivialPad (hp : 1≤p) (hq : 1≤q) (a : q*(x+p-1)+p*y≤2*r*p*q) :
    q*x+p*y+pad p q≤2*r*p*q := by
  unfold pad;split
  · have :=Int.mul_nonneg (show 0≤p-q by omega) (show 0≤q-1 by omega)
    have :=Int.mul_nonneg (show 0≤q by omega) (show 0≤q-1 by omega)
    grind
  · have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤p-1 by omega)
    grind

theorem join (hr : 1≤r) (a : h≤r) (b : l≤r) (e : atMost r q y k)
    (f : atMost r p x h) (g : atMost r w z l) (c : k≤r) :
    y+bill r k p x+bill r k w z≤q*k ∧ bill r h q y=0 ∧ bill r l q y=0 := by
  unfold bill
  have :=e.2.2.2.1
  have :=quiet f (show h+k≤2*r by omega)
  have :=quiet g (show l+k≤2*r by omega)
  have :=quiet e (show k+h≤2*r by omega)
  have :=quiet e (show k+l≤2*r by omega)
  omega

theorem between (a : 0≤x) (b : 0≤x+n*y) (lo : 0≤i) (hi : i≤n) : 0≤x+i*y := by
  by_cases u : 0≤y
  · have :=Int.mul_nonneg lo u
    omega
  have :=Int.mul_nonneg (show 0≤n-i by omega) (show 0≤-y by omega)
  grind
end E612.Junco
