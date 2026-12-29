import CragPairs
namespace E612.Burr
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
open Crag Hill Bank Spire
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

def Ht (r u x L : Int) := 1000*u*phi r x L
def Loc (u x L : Int) := 1000*2945*u*(x-L)
theorem residueSmall (a : 1≤p) (d : 1≤w) (i : 11≤q) (m : p+q+w≤30) :
    residue p q w≤200 ∧ (p+q+w≤27 → 14≤q → residue p q w≤20) := by
  have z : p*(9-p)≤20 := by
    by_cases v : p≤4
    · have :=Int.mul_nonneg (show 0≤4-p by omega) (show 0≤5-p by omega)
      grind
    have :=Int.mul_nonneg (show 0≤p-4 by omega) (show 0≤p-5 by omega)
    grind
  have bound : residue p q w≤200 := by
    by_cases h : p≤q
    · have :=Int.mul_nonneg (show 0≤q-p by omega) (show 0≤q-w+p+6 by omega)
      unfold residue;grind
    have := Int.mul_nonneg (show 0≤p-q by omega) (show 0≤28-(q-w+p) by omega)
    have := Int.mul_nonneg (show 0≤p by omega) (show 0≤p-9 by omega)
    unfold residue;grind
  refine ⟨bound,?_⟩
  intro t s
  have :=Int.mul_nonneg (show 0≤q-p by omega) (show 0≤q-w+p by omega)
  unfold residue
  have : (p-q)*(q-w+p)≤0 :=by grind
  omega

theorem sidePaid (j : suit p q w) (a : Crag.side r x L p q w) (hr : 0≤r) :
    1000*((q-p)*x-p*L)≤r*(1000*p*(2*q-27)+100) ∧
    (p+q+w≤27 → 1000*((q-p)*x-p*L)≤r*(1000*p*(2*q-27)+10)) := by
  unfold suit at j
  obtain ⟨v,g⟩:=residueSmall j.1 j.2.1 j.2.2.1 j.2.2.2.1
  unfold Crag.side at a
  constructor
  · have :=Int.mul_le_mul_of_nonneg_left v hr;grind
  intro h;have :=Int.mul_le_mul_of_nonneg_left (g h (by omega)) hr;grind

def Face (r x L p q w : Int) :=
  q*(x+L)≤p*(x+2*L+1000*r*(2*q-27))+100*r ∧
  (p+q+w≤27 → q*(x+L)≤p*(x+2*L+1000*r*(2*q-27))+10*r)
def Aux (r x L p q w : Int) :=
  q*L≤w*(x+2*L+1000*r*(2*q-27))+100*r ∧
  (p+q+w≤27 → q*L≤w*(x+2*L+1000*r*(2*q-27))+10*r)

theorem facesFit (j : suit p q w) (a : Crag.side r x L p q w) (e : Crag.side r L x w q p)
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

theorem cumulative (F : Int → Int) (a : d≤x) (i : ∀ j, d≤j → j<x → (F (j+1)-F j)*s≤t) :
    (F x-F d)*s≤(x-d)*t := by
  suffices v : ∀ n : Nat, d+(n:Int)≤x → (F (d+n)-F d)*s≤(n:Int)*t by
    have u:=v (x-d).toNat (by omega)
    rwa [show ((x-d).toNat:Int)=x-d by omega,show d+(x-d)=x by omega] at u
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have :=ih (by omega)
    have :=i (d+n) (by omega) (by omega)
    rw [Int.natCast_succ,←Int.add_assoc];grind

theorem pairAdd (ha : 0≤a) (hn : 0≤n) (g : x≤y) (j : u≤v) :
    a*x+n*u≤a*y+n*v := by
  have :=Int.mul_le_mul_of_nonneg_left g ha
  have :=Int.mul_le_mul_of_nonneg_left j hn
  omega


end E612.Burr
