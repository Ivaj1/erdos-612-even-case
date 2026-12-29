import BoxWalk
namespace E612.Seat
open Large Boxes
set_option maxHeartbeats 5400000
set_option linter.unusedVariables false
variable {r t p h j c u v w x y z : Int} {X Y Z A B : Pt} {n k : Nat}

variable {b e a g : Int}

def Phi (p a : Int) (i : Nat) := 3*((5*(i:Int)+a)%(p-1))

theorem congr (hp : 2≤p) (x a : Int) :
    Phi p a (code p x)=3*((5*x+a)%(p-1)) := by
  unfold Phi code
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (show p-1≠0 by omega))]
  rw [Int.add_emod,Int.mul_emod,Int.emod_emod]
  rw [Int.add_emod (5*x),Int.mul_emod 5 x]

theorem arc9 :
    weight 9 14 (27*r-9) x z (3*g-x-z+2)=3*(13*g-5*x-5*z+18*r-32) := by
  unfold weight;omega
theorem arc10 :
    weight 10 15 (30*r-14) x z (3*g-x-z+10)=3*(14*g-5*x-5*z+10*r) := by
  unfold weight;omega

theorem test9 :
    Phi 14 a (code 14 (27*r-9-z))-Phi 14 a (code 14 x)≤
      weight 9 14 (27*r-9) x z (3*g-x-z+2) ↔
    (5*x+a)/13-(5*(27*r-9-z)+a)/13≤g+1-9*r := by
  rw [congr (by decide),congr (by decide),arc9]
  have := Int.emod_add_mul_ediv (5*x+a) 13
  have := Int.emod_add_mul_ediv (5*(27*r-9-z)+a) 13
  omega

theorem test10 :
    Phi 15 a (code 15 (30*r-14-z))-Phi 15 a (code 15 x)≤
      weight 10 15 (30*r-14) x z (3*g-x-z+10) ↔
    (5*x+a)/14-(5*(30*r-14-z)+a)/14≤g+5-10*r := by
  rw [congr (by decide),congr (by decide),arc10]
  have := Int.emod_add_mul_ediv (5*x+a) 14
  have := Int.emod_add_mul_ediv (5*(30*r-14-z)+a) 14
  omega

theorem twelve :
    Phi 15 (-58) (code 15 (346-z))-Phi 15 (-58) (code 15 x)≤
      weight 10 15 346 x z (3*g-x-z+10) ↔
    (5*x-58)/14+(5*z-62+13)/14≤g := by
  rw [show (346:Int)=30*12-14 by decide,test10,show 5*x+ -58=5*x-58 by omega]
  have u : (5*(30*12-14-z)+ -58)/14=115-(5*z-62+13)/14 := by omega
  omega

theorem nineCycle {F : Pt → Pt → Int → Prop} {S : List Nat} {i : Nat}
    (e : Walk (edge r 9 14 1 (27*r-9) F) i i S c)
    (f : ∀ X Z s, F X Z s → ∃ g, s=3*g-X.a-Z.a+2 ∧
      (5*X.a+a)/13-(5*(27*r-9-Z.a)+a)/13≤g+1-9*r) : 0≤c := by
  have h : Phi 14 a i-Phi 14 a i≤c := by
    apply potential e
    rintro u v m ⟨X,Z,s,_,_,_,l,w,b,d⟩
    obtain ⟨g,rfl,j⟩ := f _ _ _ l
    rw [←w,←b,←d,test9];exact j
  omega

theorem twelveCycle {F : Pt → Pt → Int → Prop} {S : List Nat} {i : Nat}
    (e : Walk (edge 12 10 15 5 346 F) i i S c)
    (f : ∀ X Z s, F X Z s → ∃ g, s=3*g-X.a-Z.a+10 ∧
      (5*X.a-58)/14+(5*Z.a-62+13)/14≤g) : 0≤c := by
  have h : Phi 15 (-58) i-Phi 15 (-58) i≤c := by
    apply potential e
    rintro u v m ⟨X,Z,s,_,_,_,l,w,b,d⟩
    obtain ⟨g,rfl,j⟩ := f _ _ _ l
    rw [←w,←b,←d,twelve];exact j
  omega
end E612.Seat
