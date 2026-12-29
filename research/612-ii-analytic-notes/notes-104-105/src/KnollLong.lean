import KnollBend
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

theorem steps (hr : 72*l+5≤r) (h : 3≤l) (i : Int) (a : 0≤i) (e : i+n+1≤l) :
    arc r 9 (1+12*i) (1+12*(l-i)) (1+12*(i+n+1)) (1+12*(l-i-n-1)) (5*(n+1:Int)) := by
  have v : Range r 9:=⟨by omega,by decide⟩
  have first (j : Int) (b : 0≤j) (k : j<l) :
      arc r 9 (1+12*j) (1+12*(l-j)) (1+12*(j+1)) (1+12*(l-j-1)) 5 := by
    apply triple v (p:=2) (q:=14) (u:=2) (y:=27*r-9-12*l) (k:=1+6*l) <;> try unfold width
    all_goals omega
  induction n generalizing i with
  | zero =>
    have p:=first i a (by omega)
    rw [Int.natCast_zero,Int.add_zero,Int.sub_zero];exact p
  | succ n ih =>
    have p:=first i a (by omega)
    have q:=ih (i+1) (by omega) (by omega)
    rw [show l-(i+1)=l-i-1 by omega] at q
    have s:=Quoin.append p q
    rw [show i+1+↑n+1=i+↑(n+1)+1 by omega,
        show l-i-1-↑n-1=l-i-↑(n+1)-1 by omega,
        show 5+5*((n:Int)+1)=5*(↑(n+1)+1) by omega] at s
    exact s

theorem long (hr : 72*l+5≤r) (h : 3≤l) (v : alternating r 9 W) :
    8+2*l≤bend W (1+12*l) (27*r-10-12*l) := by
  have e:=steps hr h 0 (by decide) (n:=(l-1).toNat) (by omega)
  have b : arc r 9 1 (1+12*l) (1+12*l) 1 (5*l) := by
    rw [show (1:Int)+12*0=1 by decide,show l-0=l by omega,
      show 0+↑(l-1).toNat+1=l by omega,show l-↑(l-1).toNat-1=0 by omega,
      show (1:Int)+12*0=1 by decide,show ↑(l-1).toNat+1=l by omega] at e
    exact e
  have m : 27*r-10-12*l≤r*(1+12*l) := by
    have :=Int.mul_nonneg (show 0≤r by omega) (show 0≤l-3 by omega);grind
  have :=triangle (show Range r 9 from ⟨by omega,by decide⟩) v b (by omega) (by unfold width;omega) m
  omega

theorem required (hr : 221≤r) (v : alternating r 9 W) :
    ∃ x y, width r 9 x ∧ width r 9 y ∧ x+y=27*r-9 ∧ r<36*bend W x y := by
  let d:=(r-5)/72
  have :=long (l:=d) (by unfold d;omega) (by unfold d;omega) v
  refine ⟨1+12*d,27*r-10-12*d,?_,?_,?_,?_⟩ <;> unfold d at *
  all_goals first | omega | (unfold width;omega)
end E612.Knoll
