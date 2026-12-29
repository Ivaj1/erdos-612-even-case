import BridgeBound
namespace E612.Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {p' A B : Int}



def ceilRatio (k d : Int) := (k-1)/d + 1
theorem ratio (hk : 1≤x) (hd : 1≤y) (bound : x≤p*y) :
    1≤ceilRatio x y ∧ ceilRatio x y ≤ p := by
  unfold ceilRatio
  have := Int.ediv_nonneg (show 0≤x-1 by omega) (show 0≤y by omega)
  have := (Int.ediv_lt_iff_lt_mul hd).2 (show x-1<p*y by omega)
  omega

def leaf (r A B q : Int) : Rat :=
  let x:=A+q-1
  let y:=27*r-8-A-B
  let Y:=2*r*q-y
  if q*B≤Y then part (lend r x) 9 r x y B (ceilRatio (q*x) Y) q 1 else 2
def trunk (r A B : Int) : Nat → Rat
 | 0 => min 2 ((2-X r B)*(2-X r B))
 | n+1 => min (trunk r A B n) (leaf r A B (7+n))
def crown (r A B : Int) := trunk r A B 13

theorem stem (r A B : Int) (n : Nat) :
    trunk r A B n≤2 ∧ trunk r A B n ≤(2-X r B)*(2-X r B) ∧
    ∀ j : Int, 7≤j → j<7+n → trunk r A B n≤leaf r A B j := by
  induction n with
  | zero =>
    rw [trunk];simp only [Rat.min_def];refine ⟨by grind,by grind,?_⟩
    intro j l e;omega
  | succ n ih =>
    rw [trunk]
    have i := ih.1;have j := ih.2.1
    simp only [Rat.min_def]
    refine ⟨by grind,by grind,?_⟩
    intro j l e
    by_cases t : j<7+n
    · have := ih.2.2 j l t;grind
    rw [show j=7+n by omega];grind

theorem core (hr : 16≤r) (hp : 1≤p) (hq : 1≤q)
    (hS : R+z≤14*r-9) (hR : 1≤R) (hx : 1≤x) (hz : 1≤z)
    (e : y+z+R=27*r-8) (b : R+q=x+1) (first : q*x+p*y≤2*r*p*q)
    (last : q*z+y≤2*r*q) (sz : z≤r) (j : q≤19) :
    crown r R z ≤ part (lend r x) 9 r x y z p q 1 := by
  have qz : 1≤q*z := Int.mul_pos hq hz
  have q7 : 7≤q := by
    by_cases l : q≤6
    · have := Int.mul_le_mul_of_nonneg_left l (show 0≤2*r by omega);omega
    omega
  have bound : q*x≤p*(2*r*q-y) := by grind
  have k := ratio (Int.mul_pos hq hx) (by omega : 1≤2*r*q-y) bound
  have key := move (q:=q) (w:=1) (z:=z) hr k.1 k.2 hx (y:=y) (by omega)
  have u := (stem r R z 13).2.2 q q7 (by omega)
  unfold leaf at u
  dsimp only at u
  rw [show R+q-1=x by omega,show 27*r-8-R-z=y by omega,ite_eq_left (by omega)] at u
  exact Rat.le_trans u key

theorem exactValue : crown 32 405 23 = rate 32*(207595/12012) := by decide +kernel
end E612.Bridge
