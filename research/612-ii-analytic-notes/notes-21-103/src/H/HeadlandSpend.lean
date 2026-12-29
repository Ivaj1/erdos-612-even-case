import HeadlandSlice
namespace E612.Headland
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Face Aux facesFit Last conic)
open Moor (Finish coords coordsD coordsH coordsZ relabel level)

def Lane (r b u x L : Int) := Flint.band r x L ∧ Zone r b u x L

theorem cat {Q : Rule r b θ} (c : Carry Q x h d l v) (e : Carry Q d l j a k) :
    Carry Q x h j a (v+k) := by
  unfold Carry at *;omega

theorem follow (hr : 10000≤r) (g : 1≤u) (Q : Rule (2945*u*r) b θ)
    (s : Road r (Lane r b u) A B C D M N) :
    Carry Q (Loc u A B) (Ht r u A B) (Loc u C D) (Ht r u C D) (Duty θ u M) := by
  induction s with
  | stop h => simp [Carry,Duty]
  | move i v t ih =>
    have e:=(Bank.ends t).1
    have :=cat (move hr g Q i.1 e.1 v i.2 e.2) ih
    rw [show ∀ m n, Duty θ u (m+n)=Duty θ u m+Duty θ u n by intros;unfold Duty;grind]
    exact this


theorem collect (Q : Rule r b θ) (h0 : 0≤e) (h1 : e≤8500*r)
    (b0 : 0≤x) (i : x≤8500*r) (a : Touch r b x h)
    (u : Carry Q d j x h k) (v : Carry Q x h e l n)
    (p : cap θ*r+Q.fee (8500*r)≤1000*j+Q.fee d+t) :
    k+n≤t := by
  have :=peak Q b0 i a
  unfold Carry at *
  have m:=(limits Q (d:=0) (x:=e) (by omega) (by omega) h0).2.2.1
  omega
end E612.Headland
