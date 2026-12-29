import KnollSkew
namespace E612.Knoll
open E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}
variable {n₀ v₀ h₀ h k l o s u : Int}

theorem reflect (h : Range r t) (v : alternating r t W)
    (u : arc r t 1 x z z b)
    (e : x+y=t*(3*r-1)) (py : width r t y) (sm : y≤r*x) :
    t+x-2-4*b≤bend W x y := by
  have :=triangle h v (Quoin.append u (turn u)) e py sm;omega

theorem critical (hr : 16≤r) (v : alternating r 9 W) :
    6≤bend W 27 (27*r-36) := by
  have h : Range r 9 :=⟨by omega,by decide⟩
  have u : arc r 9 1 27 13 13 7 := by
    apply triple h (y:=27*r-33) (q:=16) (p:=4) (u:=2) (k:=7) <;> try unfold width
    all_goals omega
  have :=reflect h v u (y:=27*r-36) (by omega) (by unfold width;omega) (by omega);omega

theorem twelve (v : alternating 12 10 W) : 3≤bend W 27 323 := by
  have h : Range 12 10 :=⟨by decide,by decide⟩
  have u : arc 12 10 1 27 13 13 8 := by
    apply triple h (y:=328) (q:=18) (p:=6) (u:=4) (k:=5) <;> simp [width]
  have :=reflect h v u (y:=323) (by decide) (by unfold width;decide) (by decide);omega

theorem uniform (hr : 11≤r) (ht : 6≤t) (v : alternating r t W) :
    2≤bend W (3*t) (t*(3*r-1)-3*t) := by
  have h : Range r t:=⟨by omega,by omega⟩
  let z:=3*t/2
  have a : 3*t-1≤2*z ∧ 2*z≤3*t := by unfold z;omega
  have b : 32*t≤t*(3*r-1) := by
    have :=Int.mul_nonneg (show 0≤r-11 by omega) (show 0≤t by omega);grind
  have ty : t*(3*r-1)+(2*t-1)-3*t-z≤(2*r-6)*(2*t-1) :=by
    have :=Int.mul_nonneg (show 0≤r-11 by omega) (show 0≤t-2 by omega)
    grind
  have u : arc r t 1 (3*t) z z (2*t-1-t) := by
    apply triple h (y:=t*(3*r-1)+(2*t-1)-3*t-z) (p:=2*t-z) (q:=2*t-1)
      (u:=z-t-1) (k:=6) <;> try unfold width
    all_goals omega
  have :=reflect h v u (y:=t*(3*r-1)-3*t) (by omega) (by unfold width;omega) (by grind)
  omega

theorem exclude (hr : 11≤r) (ht : 6≤t) (F G : Int → Int) :
    ¬alternating r t (fun a b=>F b-G a) := by
  intro v
  have :=uniform hr ht v
  rw [zeroBend] at this;omega

end E612.Knoll
