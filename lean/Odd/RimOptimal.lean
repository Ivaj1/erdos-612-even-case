import Odd.RimCovered

/-! The plan parameters cannot be improved by retuning the exterior
constant, declared bounds, reach, offset or bias alone. This uses the
fixed v14 masks, prices and witnesses. -/
namespace E612.Odd.Rim
open Hex (Plan area)
open Weave.Rated (labels)
variable {j h r : ℕ} {b : ℤ} {p : Pad}
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem reach8 (pay : Vary.Paid ⟨Vary.eight.s,j,h,r,b⟩ Vary.prices8) :
    40 ≤ j := by
  let ρ : Plan := ⟨Vary.eight.s,j,h,r,b⟩
  have a : (2*(ρ.radius:ℤ)+1)*37949577216 ≤ area ρ*2229984+b*(7-8) := by
    have q := pay.2.2.2 ⟨7,by decide⟩ (by decide)
    norm_num [ρ,Vary.fee,Hex.ticks,Joint.Spec.distance,Vary.eight,Vary.prices8] at q ⊢
    exact q
  have c : (2*(ρ.radius:ℤ)+1)*665749026816 ≤ area ρ*1888224+b*(9-8) := by
    have q := pay.2.2.2 ⟨9,by decide⟩ (by decide)
    norm_num [ρ,Vary.fee,Hex.ticks,Joint.Spec.distance,Vary.eight,Vary.prices8] at q ⊢
    exact q
  have eq : (2*(ρ.radius:ℤ)+1)*1407397208064 ≤
      (2*(ρ.radius:ℤ)+1)*((3*ρ.radius+2)*4118208) := by
    linarith only [a,c,Hex.Limits.ratio ρ]
  have bound := le_of_mul_le_mul_left eq (by omega : 0 < 2*(ρ.radius:ℤ)+1)
  unfold ρ Plan.radius at bound
  dsimp only at bound
  omega

theorem optimal8 {T : Joint.Sheet Vary.eight.s}
    (hp : Safe ⟨Vary.eight.s,j,h,r,b⟩)
    (pay : Vary.Paid ⟨Vary.eight.s,j,h,r,b⟩ Vary.prices8)
    (fit : FitsPad ⟨Vary.eight.s,j,h,r,b⟩ Vary.prices8 p) (bd : Border T p)
    (lab : T.G = Link.read eight (labels Weave.Rated.U8.data))
    (pl : T.P = Link.base8.P) : 11433 ≤ r := by
  have upper := bd.1 4278 1 (by decide) (by decide) (by decide) (by decide)
  rw [lab,show Link.read eight (labels Weave.Rated.U8.data) 0 4278 1 = 711488 by decide +kernel] at upper
  have lower := bd.2 0 0 (by decide) (by decide) (by decide) (by decide)
  rw [pl,show 65536+Grid.slope (Link.base8.P) 0 0 = 34936 by decide +kernel] at lower
  have reach := reach8 pay
  have off : 145 ≤ h := by
    by_contra! low
    have hit := fit.2 ⟨17,by decide⟩ (show 3*8+3+h ≤ 3*17+3*j by omega)
    have left : (p.top:ℤ)-p.q+1394-23324 ≤ 9*33423 := hit.2.2.2.2.1
    have right : (p.q:ℤ)+1394-23324 ≤ 9*p.low := hit.2.2.2.2.2
    omega
  have gate := (hp.2.2.2.2.1 ⟨2,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide)).2
  change 17088*r*(2*3)+2848*h*(2+3)+8544*j*(max 2 3) < (9*8*r+3*h)*
    ((Joint.joint Vary.eight.s 2 3/Nat.gcd 2 3+1)*Nat.gcd 2 3) at gate
  rw [show ((Joint.joint Vary.eight.s 2 3/Nat.gcd 2 3+1)*Nat.gcd 2 3) = 1427 by decide +kernel] at gate
  norm_num at gate
  omega

theorem reach9 (pay : Vary.Paid ⟨Vary.nine.s,j,h,r,b⟩ Vary.prices9) :
    260 ≤ j := by
  let ρ : Plan := ⟨Vary.nine.s,j,h,r,b⟩
  have a : (2*(ρ.radius:ℤ)+1)*56929560576 ≤ area ρ*239232+b*(8-9) := by
    have q := pay.2.2.2 ⟨8,by decide⟩ (by decide)
    norm_num [ρ,Vary.fee,Hex.ticks,Joint.Spec.distance,Vary.nine,Vary.prices9] at q ⊢
    exact q
  have c : (2*(ρ.radius:ℤ)+1)*436529227776 ≤ area ρ*205056+b*(10-9) := by
    have q := pay.2.2.2 ⟨10,by decide⟩ (by decide)
    norm_num [ρ,Vary.fee,Hex.ticks,Joint.Spec.distance,Vary.nine,Vary.prices9] at q ⊢
    exact q
  have eq : (2*(ρ.radius:ℤ)+1)*986917576704 ≤
      (2*(ρ.radius:ℤ)+1)*((3*ρ.radius+2)*444288) := by
    linarith only [a,c,Hex.Limits.ratio ρ]
  have bound := le_of_mul_le_mul_left eq (by omega : 0 < 2*(ρ.radius:ℤ)+1)
  unfold ρ Plan.radius at bound
  dsimp only at bound
  omega

theorem optimal9 {T : Joint.Sheet Vary.nine.s}
    (hp : Safe ⟨Vary.nine.s,j,h,r,b⟩)
    (pay : Vary.Paid ⟨Vary.nine.s,j,h,r,b⟩ Vary.prices9)
    (fit : FitsPad ⟨Vary.nine.s,j,h,r,b⟩ Vary.prices9 p) (bd : Border T p)
    (lab : T.G = Link.read nine (labels Weave.Rated.U9.data))
    (pl : T.P = Adaptive.plane Weave.Rated.U9.vals) : 99981 ≤ r := by
  have upper := bd.1 4798 1 (by decide) (by decide) (by decide) (by decide)
  rw [lab,show Link.read nine (labels Weave.Rated.U9.data) 0 4798 1 = 792954 by decide +kernel] at upper
  have lower := bd.2 624 0 (by decide) (by decide) (by decide) (by decide)
  rw [pl,show 65536+Grid.slope (Adaptive.plane Weave.Rated.U9.vals) 624 0 = 36182 by decide +kernel] at lower
  have reach := reach9 pay
  have off : 808 ≤ h := by
    by_contra! low
    have hit := fit.2 ⟨19,by decide⟩ (show 3*9+3+h ≤ 3*19+3*j by omega)
    have left : (p.top:ℤ)-p.q+154-14517 ≤ 10*33423 := hit.2.2.2.2.1
    have right : (p.q:ℤ)+154-14517 ≤ 10*p.low := hit.2.2.2.2.2
    omega
  have gate := (hp.2.2.2.2.1 ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide)).2
  change 17088*r*(2*4)+2848*h*(2+4)+8544*j*(max 2 4) < (9*9*r+3*h)*
    ((Joint.joint Vary.nine.s 2 4/Nat.gcd 2 4+1)*Nat.gcd 2 4) at gate
  rw [show ((Joint.joint Vary.nine.s 2 4/Nat.gcd 2 4+1)*Nat.gcd 2 4) = 1690 by decide +kernel] at gate
  norm_num at gate
  omega

end E612.Odd.Rim
