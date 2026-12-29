import CoralSpan
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

def turn (r x L : Int) :=
  Window r L x (27*r+5-x-L) (L-1) (x-12) 14 13 1 ∧ L-1≤x-12

def ready (r x L : Int) := sector r x L ∧ 1≤L ∧ x+14*L≥14*r+70 ∧ x-12*L≥r-8

theorem turnNeeds (s : turn r x L) : ready r x L := by
  obtain ⟨j,h⟩:=s.1.b
  unfold HalfCore.Contact at h
  have :=s.1.last
  exact ⟨s.1.start,s.1.hL,by omega⟩

theorem turnOpens (hr : 16≤r) (g : ready r x L) : turn r x L := by
  unfold ready sector at g
  refine ⟨⟨?_,⟨(x+13)/14,?_⟩,⟨(27*r+17-x-L)/13,?_⟩,⟨L-1,?_⟩⟩,by omega⟩
  · constructor <;> try unfold sector
    all_goals omega
  · omega
  · unfold HalfCore.Contact;omega
  omega

theorem turnEarly (g : ready r x L) : gate r x L 1 := by
  unfold ready sector at g
  simp [gate];omega

def Gblock (r x L g : Int) := 0≤g ∧ sector r x L ∧ 1≤L ∧
  x-12*L≥r-8 ∧ (0<g → x+14*L≥14*r+70+26*(g-1))

theorem turnDown (hr : 16≤r) (s : Gblock r x L g) (f : 0<g) :
    turn r x L ∧ Gblock r (x-12) (L-1) (g-1) := by
  have :=s.2.2.2.1
  have t:=s.2.2.2.2 f
  have v:=turnOpens hr ⟨s.2.1,s.2.2.1,by omega,s.2.2.2.1⟩
  exact ⟨v,by unfold Gblock;exact ⟨by omega,v.1.finish,v.1.hz,by omega⟩⟩

inductive Mix (r : Int) : Int → Int → Int → Int → Int → Prop where
| stop {x L : Int} (ok : sector r x L) (lo : 1≤L) (hi : L≤x) : Mix r x L 0 0 0
| H {x L h n g : Int} (v : valid r x L 1)
    (tail : Mix r (x-13) (L+2-1) h n g) : Mix r x L (h+1) n g
| N {x L h n g : Int} (v : valid r x L 0)
    (tail : Mix r (x-13) (L+2-0) h n g) : Mix r x L h (n+1) g
| G {x L h n g : Int} (v : turn r x L)
    (tail : Mix r (x-12) (L-1) h n g) : Mix r x L h n (g+1)

def pre (r x L a b c g : Int) :=
  sector r x L ∧ 1≤L ∧ gate r x L 1 ∧ 0≤a ∧ 0≤b ∧ 0≤c ∧ c<g ∧
  r-8+25*a+37*b≤x-12*L ∧ 14*r+70+26*(g-1)≤x+14*L+a+15*b ∧
  (0<c → 14*r+70+26*(c-1)≤x+14*L+a) ∧
  (0<b → gate r (x-13*a-12*c) (L+a-c) 0)

def scheme (r x L h n g : Int) :=
   (g=0 ∧ region r x L h n) ∨ ∃ a b c, pre r x L a b c g ∧
    region r (x-13*a-12*g-13*b) (L+a-g+2*b) (h-a) (n-b)
end E612.Coral
