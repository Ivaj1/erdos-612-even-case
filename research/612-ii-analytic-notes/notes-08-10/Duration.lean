import Anchors
namespace E612.Spine
open Balance Seams Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {N M x z u v r L y R p q w i j A B a b : Int}

open Mixed
variable {C F k J : Int}
theorem angle (hn : 15≤N) (hm : 0<M) (ha : 1≤A) (hb : 1≤B)
    (d : B≤A) (b : band (N+1) A B) (g : den N A*i=M) (h : den N B*j=M) :
    7*(f N M A i-f N M B j) ≤ M*(32*N+16*(A-B)) := by
  have hc := Int.mul_pos (show 0<den N A by unfold den;omega) (show 0<den N B by unfold den;omega)
  have eq : 7*(f N M A i-f N M B j)* (den N A*den N B)=
      7*M*(A-B)*(1900*N^2-den N A*den N B) := by
    have d1 := congrArg (fun t:Int => 475*N^2*den N B*t) g
    have d2 := congrArg (fun t:Int => 475*N^2*den N A*t) h
    unfold band at b
    unfold f
    rw [show lift N A=0 by unfold lift;omega,show lift N B=0 by unfold lift;omega]
    unfold den at *
    grind (ringSteps := 240000)
  have ld : 15*N*(15*N+4*(A-B))≤den N A*den N B := by
    have := mul (show 0≤den N B-15*N by unfold den;omega) (show 0≤den N A by unfold den;omega)
    have := mul (show 0≤den N A-(15*N+4*(A-B)) by unfold den;omega) (show 0≤15*N by omega)
    grind
  have poly : 0≤7200*N^2-6205*N*(A-B)+1380*(A-B)^2 := by
    have := Balance.sq (2760*(A-B)-6205*N)
    have := Balance.sq N
    grind
  have h1 := mul (show 0≤M by omega) (mul (show 0≤N by omega) poly)
  have h2 := mul (show 0≤M by omega) (mul (show 0≤32*N+23*(A-B) by omega)
    (show 0≤den N A*den N B-15*N*(15*N+4*(A-B)) by omega))
  apply Int.le_of_mul_le_mul_right _ hc
  rw [eq]
  grind (ringSteps := 320000)

theorem shortSide (s : Scale r) (hr : 16≤r) (ha : 1≤A) (hb : 1≤B) (hc : 1≤C) (hd : 1≤F)
    (h : lit r A B) (b : band r C F) (path : Path r A B C F k)
    (eq : 3*k=(3*r-1)*J+(C-F)-(A-B))
    (bad : 4*s.M*(reserve r A B+12*k)<T s C F) :
    F<C ∧ 8*J≤7*r+29 ∧ 7*J-(C-F)≤2*r+30 := by
  have ap := anchor hr ha hb hc hd h b path
  have hm := s.pos
  have cg := s.rule C hc (by unfold band at b;omega)
  have dg := s.rule F hd (by unfold band at b;omega)
  have g : band (r-1+1) C F := by rw [Int.sub_add_cancel]; exact b
  have pr : 0<f (r-1) s.M C (s.g C)-f (r-1) s.M F (s.g F) := by
    by_cases v : f (r-1) s.M C (s.g C)≤f (r-1) s.M F (s.g F)
    · have := mul (show 0≤3*r-1 by omega)
        (show 0≤f (r-1) s.M F (s.g F)-f (r-1) s.M C (s.g C) by omega)
      have := mul (show 0≤s.M by omega) (show 0≤reserve r A B+12*k-4*(C-F) by omega)
      unfold T val at bad
      grind
    omega
  have cf : F<C := by
    by_cases d : C≤F
    · have := smallF (by omega) hm hc hd d g cg dg;omega
    omega
  have lim := magnitude (by omega) hm hc hd g cg dg
  have lim' := angle (by omega) hm hc hd (by omega) g cg dg
  have z : 0≤reserve r A B := by
    unfold reserve
    have := Seams.nn (show 0≤r by omega)
      (show 0≤max 0 (room2 r A B-30) by omega);omega
  have edge : 16*(A-B)≤74*(3*r-1) := by unfold lit at h;omega
  have ee := congrArg (fun x:Int => 16*s.M*x) eq
  have boundA : 16*s.M*J-74*s.M < f (r-1) s.M C (s.g C)-f (r-1) s.M F (s.g F) := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0≤3*r-1 by omega)
    have := mul (show 0≤s.M by omega) z
    have := mul (show 0≤s.M by omega) (show 0≤74*(3*r-1)-16*(A-B) by omega)
    unfold T val at bad
    grind
  refine ⟨cf,?_,?_⟩
  · have e : 16*J-74<14*(r-1) := by
      apply Int.lt_of_mul_lt_mul_left _ (show 0≤s.M by omega)
      grind
    omega
  have e : 7*(16*J-74)<32*(r-1)+16*(C-F) := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0≤s.M by omega)
    grind
  omega
end E612.Spine
