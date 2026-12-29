import LaneRun
namespace E612.Lane
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W D A : Int}

theorem close (s : Seat.Setup r t P H b)
    (a : 0≤n) (link : 2*(D+H)+(P-1)*n=b)
    (v : b-(D+H)≤(2*r-H)*P)
    (z : 1-t+(2*P+1-3*t)*n-2*g<0)
    (arm : Walk r t (D+H) H x x (-g)) : Counter r t := by
  obtain ⟨X,Y,m,u,h⟩ := arm.join arm.rev
  have r0 := s.hr;have h0 := s.hh;have h1 := s.bound;have e := s.high
  have w : Port r t H (D+H) (Seat.seat H) := by
    unfold Port Good
    simp [Seat.seat]
    omega
  have hX : Seat.endOK r t H X := by unfold Seat.endOK; exact ⟨m.2.1,by have := m.2.2;omega⟩
  have hY : Seat.endOK r t H Y := by unfold Seat.endOK; exact ⟨u.2.1,by have := u.2.2;omega⟩
  have q := Seat.bridge (n:=n.toNat) s hY hX (by rw [u.1];omega) (by rw [m.1];omega)
    (by rw [u.1,m.1,Int.toNat_of_nonneg a];omega)
  rw [Int.toNat_of_nonneg a] at q
  exact ((Segment.join (h _ _ w w) q).closed (by omega)).counter
end E612.Lane
