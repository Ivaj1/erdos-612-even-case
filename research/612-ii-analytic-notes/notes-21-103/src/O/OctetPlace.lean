import OctetGain
namespace E612.Octet
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

def Position (r x L p q w : Int) (k A B : Rat) : Prop :=
  0≤k ∧ k≤1 ∧ ((r:Rat)+3/2)*A=x-1-((q:Rat)-w)*k ∧ ((r:Rat)+3/2)*B=L-1+((q:Rat)-p)*k
def Along (p q : Int) (r x L : Int) (h : Int) :=
  q*(x-1)≤p*(x+L-2+(2*q-24)*r+3*(q-12))+h
def Tiny (p q w : Int) :=
    (p=13 ∧ q=11 ∧ w=1) ∨ (p=12 ∧ q=11 ∧ w=2) ∨
    (p=15 ∧ q=10 ∧ w=1) ∨ (p=14 ∧ q=10 ∧ w=2)
theorem endpoint (s : Step r L x y z R p q w) :
    q*(x-1)≤p*(x+L-2+(2*q-24)*r+3*(q-12))+(p*(10-p-3*(q-12))-q) ∧
    q*(R-1)≤p*(R+z-2+(2*q-24)*r+3*(q-12))+(p*(10-p-3*(q-12))-q)-(q-p)*(q+p-w) := by
  have := congrArg (fun a => p*a) s.triple
  have := congrArg (fun a => p*a) s.left
  have := congrArg (fun a => q*a) s.right
  have := congrArg (fun a => p*a) s.right
  have := s.first;grind
theorem loEnds (s : Step r L x y z R p q w) (h : p+q+w≤24) :
    Along p q r x L 0 ∧ Along p q r R z 0 := by
  have l := (short s).l13 (by omega)
  have p1 := s.hp;have w1 := s.hw
  have := Int.mul_nonneg (show 0≤q-p by omega) (show 0≤q+p-w by omega)
  have := Int.mul_nonneg (show 0≤p by omega) (show 0≤q-13 by omega)
  have sq : 0≤(2*p-7)*(2*p-7) := by
    by_cases m : 0≤2*p-7
    · exact Int.mul_nonneg m m
    have := Int.mul_nonneg (show 0≤7-2*p by omega) (show 0≤7-2*p by omega)
    grind
  have e : p*(10-p-3*(q-12))-q≤ -1 := by grind
  have := endpoint s
  unfold Along;omega

theorem smallEnds (s : Step r L x y z R p q w) (h : Tiny p q w ∨ Tiny w q p) :
    Along p q r x L 125 ∧ Along p q r R z 125 := by
  have := endpoint s
  unfold Along
  unfold Tiny at h
  rcases h with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|
    (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> omega

theorem reflect (s : Step r L x y z R p q w) (v : Position r x L p q w k A B) :
    Position r z R w q p (1-k) B A := by
  rcases v with ⟨a,b,c,d⟩
  have := congrArg (fun a : Int => (a:Rat)) s.left
  have := congrArg (fun a : Int => (a:Rat)) s.right
  unfold Position;grind

theorem blend {u : Int} (s : Step r L x y z R p q w) (v : Position r x L p q w k A B)
    (v1 : Along p q r x L u ∧ Along p q r R z u) (sl : (u:Rat)≤((r:Rat)+3/2)*d) :
    (q:Rat)*A≤(p:Rat)*(A+B+2*q-24)+d := by
  rcases v with ⟨a,b,c,f⟩
  have x1 := congrArg (fun t : Int => (t:Rat)) s.left
  have x2 := congrArg (fun t : Int => (t:Rat)) s.right
  have n : 0<(r:Rat)+3/2 := by have := Rat.intCast_le_intCast.mpr s.hr;grind
  have eq1 : ((r:Rat)+3/2)*A=(1-k)*x+k*R-1 := by grind
  have eq2 : ((r:Rat)+3/2)*B=(1-k)*L+k*z-1 := by grind
  unfold Along at v1
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr v1.1) (show 0≤1-k by grind)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr v1.2) a
  have := congrArg (fun t => (q:Rat)*t) eq1
  have := congrArg (fun t => (p:Rat)*t) eq1
  have := congrArg (fun t => (p:Rat)*t) eq2
  apply Rat.le_of_mul_le_mul_left _ n;grind

theorem inLoss (s : Step r L x y z R p q w) (v : Position r x L p q w k A B)
    (h : p+q+w≤24) :
    (q:Rat)*A≤(p:Rat)*(A+B+2*q-24) ∧ (q:Rat)*B≤(w:Rat)*(A+B+2*q-24) := by
  have := blend (d:=0) s v (loEnds s h) (by grind)
  have := blend (d:=0) (flip s) (reflect s v) (loEnds (flip s) (by omega)) (by grind)
  grind

theorem room (s : Step r L x y z R p q w) (v : Position r x L p q w k A B) (h : Tiny p q w) :
    Near p q w A B := by
  have e := Rat.intCast_le_intCast.mpr s.hr
  have := blend (d:=1/5) s v (smallEnds s (.inl h)) (by grind)
  have := blend (d:=1/5) (flip s) (reflect s v) (smallEnds (flip s) (.inr h)) (by grind)
  unfold Near;grind
end E612.Octet
