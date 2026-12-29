import NessBase
namespace E612.Ness
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Crag Hill Bank Spire
open Burr (Ht Loc Face Aux facesFit Last conic)
open Burr (Finish coords coordsD coordsH coordsZ relabel level)

def room (r b x : Int) :=
  max 0 (4330000*r-2160*x-600000*b+
    max (max (600*(49000*r-5*x)) (120*(215000*r-14*x))) (15000000*r))

theorem hinge (Q : Rule r b θ) (z : 3*r≤b) (u : 0≤x) (v : x<8500*r) :
    diff Q.fee x≤room r b x-room r b (x+1) := by
  obtain ⟨_,i,_,_,e,h⟩:=Q.unit x u v
  have :=Q.shift.1
  unfold grade at i
  have :=e (by omega)
  by_cases t : bend r b x
  · have :=h t
    unfold room;omega
  unfold bend at t
  unfold room
  omega

theorem upper (Q : Rule r b θ) (u : 0≤x) (v : x≤8500*r) :
    Q.fee (8500*r)-Q.fee x≤4000*(8500*r-x) ∧
    (-7*r<b → Q.fee (8500*r)-Q.fee x≤3500*(8500*r-x)) ∧
    (-r<b → Q.fee (8500*r)-Q.fee x≤3000*(8500*r-x)) ∧
    (r<b → 5251*r≤x → Q.fee (8500*r)-Q.fee x≤1000*(8500*r-x)) ∧
    (3*r≤b → Q.fee (8500*r)-Q.fee x≤room r b x) := by
  have h (i : Int) (m : x≤i) (n : i<8500*r) := Q.unit i (by omega) n
  have :=Q.shift.1
  constructor
  · have :=Burr.cumulative Q.fee (s:=1) (t:=4000) v (by
      intro i m n;have :=(h i m n).2.1;unfold grade diff at this;omega)
    omega
  constructor
  · intro j
    have :=Burr.cumulative Q.fee (s:=1) (t:=3500) v (by
      intro i m n;have :=(h i m n).2.1;unfold grade diff at this;omega)
    omega
  constructor
  · intro j
    have :=Burr.cumulative Q.fee (s:=1) (t:=3000) v (by
      intro i m n;have :=(h i m n).2.1;unfold grade diff at this;omega)
    omega
  constructor
  · intro z j
    have :=Burr.cumulative Q.fee (s:=1) (t:=1000) v (by
      intro i m n;have :=(h i m n).2.2.2.2.1 z (by omega);unfold diff at this;omega)
    omega
  intro z
  have :=Burr.cumulative (fun i=>Q.fee i+room r b i) (s:=1) (t:=0) v (by
    intro i m n;have :=hinge Q z (x:=i) (by omega) n;unfold diff at this;omega)
  have : 0≤room r b (8500*r) :=by unfold room;omega
  omega

theorem first (Q : Rule r b θ) (i : Floor r b x h)
    (a : 3981000*r-216*x≤40*h+1850000*K)
    (z : 71020*r≤2*h+37000*K) :
    cap θ*r+Q.fee (8500*r)≤1000*h+Q.fee x+500000*θ*K := by
  obtain ⟨v,l,t,j,k⟩:=upper Q i.1 i.2.1
  have :=Q.shift.1
  rcases Q.rate with ⟨rfl,e⟩|⟨rfl,e⟩
  · unfold Floor at i;unfold cap;split <;>omega
  specialize k e
  unfold Floor at i;unfold room at k;unfold cap;split <;>omega

theorem last (Q : Rule r b θ) (i : Floor r b x h)
    (a : 4004000*r+4*(850000*r-100*x)≤100*h+2550000*K)
    (z : 3548000*r+3*(850000*r-100*x)≤100*h+1850000*K) :
    cap θ*r+Q.fee (8500*r)≤1000*h+Q.fee x+500000*θ*K := by
  have :=upper Q i.1 i.2.1
  have :=Q.shift.1;have :=i.2.1
  rcases Q.rate with ⟨rfl,e⟩|⟨rfl,e⟩ <;>unfold cap <;>split <;>omega

def Zone (r b u x L : Int) := Floor (2945*u*r) b (Loc u x L) (Ht r u x L)

theorem ticket (g : 1≤u) (Q : Rule (2945*u*r) b θ)
    (i : Zone r b u x L) (k0 : openKey r x L K) :
    cap θ*(2945*u*r)+Q.fee (8500*(2945*u*r)) ≤
      1000*Ht r u x L+Q.fee (Loc u x L)+500000*θ*2945*u*K := by
  rw [show 500000*θ*2945*u*K=500000*θ*(2945*u*K) by grind]
  rcases k0.2.2.2 with a|a
  · have :=Int.mul_le_mul_of_nonneg_left a (show 0≤u by omega)
    have :=Int.mul_le_mul_of_nonneg_left k0.2.2.1 (show 0≤u by omega)
    apply first Q i <;>simp only [Loc,Ht] <;>grind
  have :=Int.mul_le_mul_of_nonneg_left a.1 (show 0≤u by omega)
  have :=Int.mul_le_mul_of_nonneg_left a.2 (show 0≤u by omega)
  apply last Q i <;>simp only [Loc,Ht] <;>grind
end E612.Ness
