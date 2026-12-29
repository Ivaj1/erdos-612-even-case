import CliffWalk
import FlintPairs
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
open Flint Hill Bank Spire
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

def Ht (r u x L : Int) := 1000*u*phi r x L
def Loc (u x L : Int) := 1000*2945*u*(x-L)
def Duty (u v : Int) := -(51000000*2945*u*v)
def Zone (r b u x L : Int) := Floor (2945*u*r) b (Loc u x L) (Ht r u x L)

theorem residueSmall (a : 1≤p) (d : 1≤w) (i : 11≤q) (m : p+q+w≤30) :
    residue p q w≤1000 ∧ (p+q+w≤27 → 14≤q → residue p q w≤20) := by
  have z : p*(9-p)≤20 := by
    by_cases v : p≤4
    · have :=Int.mul_nonneg (show 0≤4-p by omega) (show 0≤5-p by omega)
      grind
    have :=Int.mul_nonneg (show 0≤p-4 by omega) (show 0≤p-5 by omega)
    grind
  have y : (p-q)*(q-w+p)≤980 := by
    by_cases h : p≤q
    · have :=Int.mul_nonneg (show 0≤q-p by omega) (show 0≤q-w+p+6 by omega)
      grind
    have := Int.mul_nonneg (show 0≤p-q by omega) (show 0≤30-(q-w+p) by omega)
    grind
  refine ⟨by unfold residue;omega,?_⟩
  intro t s
  have :=Int.mul_nonneg (show 0≤q-p by omega) (show 0≤q-w+p by omega)
  unfold residue
  have : (p-q)*(q-w+p)≤0 :=by grind
  omega

theorem sidePaid (j : suit p q w) (a : Flint.side r x L p q w) (hr : 0≤r) :
    1000*((q-p)*x-p*L)≤r*(1000*p*(2*q-27)+100) ∧
    (p+q+w≤27 → 1000*((q-p)*x-p*L)≤r*(1000*p*(2*q-27)+2)) := by
  unfold suit at j
  obtain ⟨v,g⟩:=residueSmall j.1 j.2.1 j.2.2.1 j.2.2.2.1
  unfold Flint.side at a
  constructor
  · have :=Int.mul_le_mul_of_nonneg_left v hr;grind
  intro h;have :=Int.mul_le_mul_of_nonneg_left (g h (by omega)) hr;grind

def Face (r x L p q w : Int) :=
  q*(x+L)≤p*(x+2*L+1000*r*(2*q-27))+100*r ∧
  (p+q+w≤27 → q*(x+L)≤p*(x+2*L+1000*r*(2*q-27))+2*r)
def Aux (r x L p q w : Int) :=
  q*L≤w*(x+2*L+1000*r*(2*q-27))+100*r ∧
  (p+q+w≤27 → q*L≤w*(x+2*L+1000*r*(2*q-27))+2*r)

theorem facesFit (j : suit p q w) (a : Flint.side r x L p q w) (e : Flint.side r L x w q p)
    (hr : 0≤r) (g : 0≤k) :
    Face (k*r) (1000*k*(x-L)) (1000*k*L) p q w ∧ Aux (k*r) (1000*k*(x-L)) (1000*k*L) p q w := by
  obtain ⟨t,t'⟩:=sidePaid j a hr
  obtain ⟨f,f'⟩:=sidePaid (by unfold suit at *;omega : suit w q p) e hr
  unfold Face Aux
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have :=Int.mul_le_mul_of_nonneg_left t g;grind
  · intro l;have :=Int.mul_le_mul_of_nonneg_left (t' l) g;grind
  · have :=Int.mul_le_mul_of_nonneg_left f g;grind
  · intro l;have :=Int.mul_le_mul_of_nonneg_left (f' (by omega)) g;grind

theorem realize (j : suit p q w) (c : Cut r b x y)
    (s : Face r x y p q w ∧ Aux r x y p q w) : Fit r b x y p q w :=
  ⟨c,j.1,j.2.1,j.2.2.1,j.2.2.2.1,j.2.2.2.2.1,j.2.2.2.2.2.1,s.1.1,s.2.1,
     fun h => ⟨s.1.2 h,s.2.2 h⟩⟩

end E612.Cliff
