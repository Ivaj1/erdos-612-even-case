import ChannelDivide
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}
variable {i j0 k n : Nat}
variable (s : Line r n)

def Green (s : Line r n) (P : Nat → Rat) : Prop :=
  ∀ i, i<n → ¬forward s i → ¬reverse s i → s.T i<s.T (i+1) →
    ∃ c b, Room 12 c b ∧ P (i+1)-P i ≤ ((s.Q i:Rat)-s.W i)*c+((s.P i:Rat)-s.Q i)*b

def Low (s : Line r n) (P : Nat → Rat) : Prop :=
  ∀ i, i<n → s.T (i+1)≤s.T i → P (i+1)-P i≤((s.T (i+1)-s.T i:Int):Rat)

theorem middleSum (P : Nat → Rat) (g : Green s P) (a : Low s P) {l d : Nat}
    (f : Quiet s l d) (u : d≤n) (lo : l≤k) (hi : k≤d) :
    P k-P l≤((s.T k-s.T l:Int):Rat) := by
  induction k with
  | zero =>
    have : l=0 := by omega
    subst l;grind
  | succ i ih =>
    by_cases e : l=i+1
    · subst l;grind
    have h := ih (by omega) (by omega)
    by_cases v : s.T (i+1)≤s.T i
    · have := a i (by omega) v;grind
    have v0 := f i (by omega) hi
    obtain ⟨c,b,y,r1⟩ := g i (by omega) v0.1 v0.2 (by omega)
    have := middle s f u (by omega : l≤i) hi (by omega) y
    grind

theorem assembleBill (hr : r<1010) (P : Nat → Rat) (start stop : Rat)
    (t1 : ∀ l, l≤n → Left s l → (∀ j, j≤l → s.T j≤s.T l) →
       P l≤start+((s.T l-s.T 0:Int):Rat))
    (t2 : ∀ d, d≤n → Right s d → (∀ j, d≤j → j≤n → s.T d≤s.T j) →
       -P d≤stop+((s.T n-s.T d:Int):Rat))
    (g : Green s P) (a : Low s P) :
    0≤start+stop+((s.T n-s.T 0:Int):Rat) := by
  obtain ⟨l,d,h,e,u,v,b,w,q⟩ := parts s hr
  have := middleSum s P g a q e h (by omega)
  have := t1 l (by omega) u b
  have := t2 d e v w
  grind
end E612.Channel
