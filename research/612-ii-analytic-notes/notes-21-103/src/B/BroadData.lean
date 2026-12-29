import LargePort
namespace E612.Large.Broad
set_option maxHeartbeats 5200000
set_option linter.unusedVariables false
variable {r τ n P p H C e x B i j m w U D q a b : Int}

structure Data (r τ n P p H C e : Int) : Prop where
  rank : 87≤r
  size : 142≤τ
  count : 1≤n ∧ (8*n-1≤r ∨ n=1) ∧ r≤8*n+6
  rem : (2*r-1)*P=τ*(3*r-1)+e
  rangeE : 0≤e ∧ e≤2*r-2
  slope : P+9≤4*p ∧ 4*p≤P+12
  seam : 1≤H ∧ H≤2
  res : 2*C=2*r-2*n-e-3*H

theorem choose (hr : 87≤r) (ht : 142≤τ) : ∃ n P p H C e, Data r τ n P p H C e := by
  let d := τ*(3*r-1)
  have hd : 1≤d := Int.mul_pos (show 0<τ by omega) (show 0<3*r-1 by omega)
  let P := num d (2*r-1)
  let n := max 1 ((r+1)/8)
  let p := (P+12)/4
  let e := (2*r-1)*P-d
  let H := 1+((2*r-2*n-e-3)%2)
  let C := (2*r-2*n-e-3*H)/2
  have t := ceil_spec hd (show 1≤2*r-1 by omega)
  have h : 0≤e ∧ e≤2*r-2 := by unfold e P;grind
  refine ⟨n,P,p,H,C,e,hr,ht,?_,?_,h,?_,?_,?_⟩
  · unfold n;omega
  · unfold e d;omega
  · unfold p;omega
  · unfold H;omega
  unfold C H;omega

theorem bounds (s : Data r τ n P p H C e) :
    1≤n ∧ 4*n≤r ∧ 3*τ<2*P ∧ 214≤P ∧ 1≤p ∧ p≤P ∧
      -n-2≤C ∧ C≤r-n-2 ∧ C≤8*n ∧ 11≤n ∧ 4*p≥P+9 ∧ 4*p≤P+12 := by
  have := s.rank;have := s.size;have := s.count; have := s.rangeE
  have := s.seam;have := s.res;have := s.slope
  have u : 3*τ<2*P := by
    have := s.rem
    by_cases z : 2*P≤3*τ
    · have := Int.mul_le_mul_of_nonneg_left z (show 0≤2*r-1 by omega)
      grind
    omega
  omega

theorem largeD (s : Data r τ n P p H C e) : r*P≤τ*(3*r-1) ∧ 1≤r*P := by
  have := s.rank;have := s.rem;have := s.rangeE;have := bounds s
  have := Int.mul_pos (show 0<r by omega) (show 0<P by omega)
  have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤P-2 by omega)
  grind

theorem balance (s : Data r τ n P p H C e) :
    1-τ+(2*r-1-2*n)*(2*P+1-3*τ)+(3*p-3*τ)*n+(n*P+C)<0 := by
  have k := bounds s;have h := s.count
  have := s.rangeE;have := s.rem;have := s.seam;have := s.res
  have := s.size
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤P-p-τ-16 by omega)
  grind
end E612.Large.Broad
