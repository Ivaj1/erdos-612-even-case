import HalfCore
/-! Local arithmetic of the incompatible arcs. The concatenation into
periodic test words is specified and proved in the accompanying note. -/
namespace E612.Connectors
open HalfCore
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
variable {r b k B C X Y m n u : Int}

theorem parameters (hr : 16≤r) (hk : k=(15*r+16)/13) (hb : b=13*k-15*r+9)
    (h : B=6*r-b/2) (g : C=6*r-(b-b/2)) :
    1≤k ∧ 13≤b ∧ b≤25 ∧ 6*r-13≤C ∧ C≤B ∧ B≤6*r ∧
    13*k+B+C=27*r-9 ∧ 26*(5*k+1-9*r)+7*(B+C-2)=3*b-78 := by
  omega

theorem flank (hr : 16≤r) (l : 6*r-13≤B) (h : B≤6*r) (v : Y=27*r-1-B)
    (h1 : (m-1)*9<B) (h2 : B≤m*9) (g1 : (n-1)*16<Y) (g2 : Y≤n*16)
    (e : B-15≤u) :
    Contact r (B-15) 8 Y u 1 16 8 ∧ Contact r 8 Y B 1 16 9 n ∧
      Contact r Y B 1 16 9 1 m := by
  have q : 7*m≤5*r+1 := by omega
  have f : B+Y≤9*m+(2*r-m)*16 := by omega
  have z : n≤2*r-8 := by omega
  have := Int.mul_nonneg (show 0≤2*r-9 by omega) (show 0≤u by omega)
  have w : B-15≤(2*r-8)*u := by grind
  unfold Contact
  by_cases c : n+m≤2*r <;> omega

theorem joinPair (hr : 16≤r) (p : X+Y=27*r+4)
    (s : 6*r≤X) (t : 6*r≤Y)
    (m1 : (m-1)*14<X) (m2 : X≤m*14) (n1 : (n-1)*14<Y) (n2 : Y≤n*14) :
    Contact r 1 X Y 1 14 14 m ∧ Contact r X Y 1 14 14 1 n := by
  unfold Contact
  omega

theorem core (hr : 16≤r) (e : 1≤u)
    (g1 : (n-1)*16<27*r-21) (g2 : 27*r-21≤n*16) :
    Contact r 1 14 (27*r-21) u 3 16 5 ∧
    Contact r 14 (27*r-21) 14 3 16 3 n := by
  have := Int.mul_nonneg (show 0≤2*r-5 by omega) (show 0≤u-1 by omega)
  have : 1≤(2*r-5)*u := by grind
  unfold Contact
  omega

theorem tightHalf (hr : 16≤r) (e : 1≤u)
    (g1 : (n-1)*14<27*r-23) (g2 : 27*r-23≤n*14) :
    Contact r 7 14 (27*r-23) u 7 14 2 ∧
    Contact r 14 (27*r-23) 14 7 14 8 n ∧
    Contact r (27*r-23) 14 8 14 8 u 2 := by
  have := Int.mul_nonneg (show 0≤2*r-2 by omega) (show 0≤u-1 by omega)
  have : 8≤(2*r-2)*u := by grind
  unfold Contact
  omega

-- P/Q is the proposed slope. This is the coefficient contradiction
-- after clearing a positive denominator.
theorem noSlope (hr : 16≤r) (hk : k=(15*r+16)/13) (hb : b=13*k-15*r+9)
    (h : B=6*r-b/2) (g : C=6*r-(b-b/2))
    (P Q : Int) (hQ : 0<Q) (a : 26*P≤7*Q) :
    (5*k+1-9*r)*Q+(B+C-2)*P<0 := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := parameters hr hk hb h g
  have := Int.mul_nonneg (show 0≤B+C-2 by omega) (show 0≤7*Q-26*P by omega)
  have ma := congrArg (fun v => v*Q) a8
  have := Int.mul_pos hQ (show 0<78-3*b by omega)
  grind
end E612.Connectors
