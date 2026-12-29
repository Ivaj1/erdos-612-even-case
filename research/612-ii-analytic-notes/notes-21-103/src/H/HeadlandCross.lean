import HeadlandSpend
namespace E612.Headland
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Face Aux facesFit Last conic)
open Moor (Finish coords coordsD coordsH coordsZ relabel level)

inductive End (θ r b u x L z R m : Int) : Int → Int → Int → Prop where
| stop (h : 0≤m) : End θ r b u x L z R m (Loc u x L) (Ht r u x L) 0
| slice {i : Int} (h : m<0) (g : 1≤i) (eq : u=i*((x-L)+(z-R)))
    (f : Floor (2945*u*r) b 0 (15*Last i x L z R)) :
    End θ r b u x L z R m 0 (15*Last i x L z R) (Debt θ i x L m)

theorem finalStep (hr : 10000≤r) (g : 1≤u) (Q : Rule (2945*u*r) b θ)
    (s : Lane r b u x L) (j : R≤z) (v : Window r L x y z R p q w)
    (a : End θ r b u x L z R (p+q+w-27) d h t) :
    Carry Q (Loc u x L) (Ht r u x L) d h t ∧ 0≤d ∧ d≤8500*(2945*u*r) := by
  have i:=s.2;unfold Zone Floor at i
  cases a with
  | stop m => exact ⟨by unfold Carry;omega,by omega⟩
  | slice n gi eq f =>
    exact ⟨sliceStep hr g gi Q s.1 j v (by omega) eq i f,by have  :=Q.shift.1;omega⟩

theorem toBill (hθ : 0<θ) (g : 1≤u) (f : L≤x) (j : R≤z)
    (a : End θ r b u x L z R m d h t)
    (o : Duty θ u M+t≤500000*θ*2945*u*K) :
    Sea.bill (x-L) (z-R) m≤((K+2*M:Int):Rat) := by
  unfold Duty at o
  cases a with
  | stop e =>
    have : 0≤K+2*M := by
      by_cases k : 0≤K+2*M
      · exact k
      have := Int.mul_pos (Int.mul_pos hθ (show 0<u by omega)) (show 0< -(K+2*M) by omega)
      grind
    have := Rat.intCast_le_intCast.mpr this
    have := Rat.intCast_le_intCast.mpr e
    unfold Sea.bill;split <;>first|omega|grind
  | @slice i e ig eq w =>
    have p0 : 0<(x-L)+(z-R) := by
      by_cases o0 : (x-L)+(z-R)=0
      · rw [o0] at eq;omega
      omega
    have k1 : 2*(x-L)*(-m)≤((x-L)+(z-R))*(K+2*M) := by
      by_cases k : 2*(x-L)*(-m)≤((x-L)+(z-R))*(K+2*M)
      · exact k
      have := Int.mul_pos (Int.mul_pos hθ (show 0<i by omega))
        (show 0<2*(x-L)*(-m)-((x-L)+(z-R))*(K+2*M) by omega)
      rw [eq] at o;unfold Debt at o;grind
    obtain ⟨_,_,u0⟩:= Sea.sliceData (show 0≤x-L by omega) (show 0≤z-R by omega) p0
    have :=Rat.intCast_le_intCast.mpr k1
    have :=Rat.intCast_lt_intCast.mpr p0
    unfold Sea.bill
    rw [ite_eq_left e]
    by_cases v0 : 2*(-(m:Rat))*Sea.slice (x-L) (z-R)≤((K+2*M:Int):Rat)
    · exact v0
    have x0 : (0:Rat)<((x-L:Int):Rat)+((z-R:Int):Rat) :=by grind
    have w0 : (0:Rat)<2*(-(m:Rat))*Sea.slice (x-L) (z-R)-((K+2*M:Int):Rat) :=by grind
    have := Rat.mul_pos x0 w0
    have :=congrArg (fun z=>z*(m:Rat)) u0
    grind
end E612.Headland
