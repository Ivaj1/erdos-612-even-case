import CliffPortion
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
open Flint Hill Bank Spire
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

def Lane (r b u x L : Int) := Flint.band r x L ∧ Zone r b u x L

theorem cat (c : Carry r b x h d l v) (e : Carry r b d l j a k) :
    Carry r b x h j a (v+k) := by
  unfold Carry at *;omega

theorem follow (hr : 10000≤r) (g : 1≤u) (c : Shift (2945*u*r) b)
    (s : Road r (Lane r b u) A B C D M N) :
    Carry (2945*u*r) b (Loc u A B) (Ht r u A B) (Loc u C D) (Ht r u C D) (Duty u M) := by
  induction s with
  | stop h => simp [Carry,Duty]
  | move i v t ih =>
    have e:=(Bank.ends t).1
    have :=cat (move hr g c i.1 e.1 v i.2 e.2) ih
    rw [show ∀ m n, Duty u (m+n)=Duty u m+Duty u n by intros;unfold Duty;grind]
    exact this

theorem ticket (g : 1≤u) (c : Shift (2945*u*r) b)
    (i : Zone r b u x L) (k0 : openKey r x L K) :
    40100000*(2945*u*r)+fee (2945*u*r) b (8500*(2945*u*r)) ≤
      1000*Ht r u x L+fee (2945*u*r) b (Loc u x L)+25500000*2945*u*K := by
  have iv:=i
  unfold Zone Floor at i
  have v:=(limits c i.2.1).2.1
  have y:=c.2.2
  rcases k0.2.2.2 with a|a
  · unfold firstKey at a
    have :=Int.mul_le_mul_of_nonneg_left a (show 0≤u by omega)
    have :=c.1
    unfold Loc Ht at *
    grind
  unfold lastKey at a
  have :=Int.mul_le_mul_of_nonneg_left a.1 (show 0≤u by omega)
  have :=c.1
  unfold Loc Ht at *
  grind

theorem collect (s : Shift r b) (h0 : 0≤e)
    (i : x≤8500*r) (a : Touch r b x h)
    (u : Carry r b d j x h k) (v : Carry r b x h e l n)
    (p : 40100000*r+fee r b (8500*r)≤1000*j+fee r b d+t) :
    k+n≤t := by
  have :=peak s i a
  have m:=(limits s h0).2.2.1
  have : mass r b 0=0 := by unfold mass low run gap;unfold Shift at s;omega
  unfold Carry at *
  omega

end E612.Cliff
