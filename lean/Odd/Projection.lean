import Odd.PhaseRule
import Odd.Orbit

/-! Exact integral projection in rank and degree. Once the excess word
is fixed the displacement from a reference solution is three-periodic. -/
namespace E612.Odd.Phase
open Scalar Finset
variable {r s t d k K D n : ℕ} {a b u m : ℕ → ℕ}

def project (d K D : ℕ) (a u m : ℕ → ℕ) :=
  capOK K D u m ∧
  Box (fun i => (low K D u m i:ℤ)-a (i+2)) (fun i => (high u m i:ℤ)-a (i+2)) ((D:ℤ)-d)

theorem displacement (h : Word k d n a u) (g : Word K D n b u) :
    Function.Periodic (fun i => (b i:ℤ)-a i) 3 := by
  intro i
  have := h.drift i
  have := g.drift i
  dsimp only
  omega

theorem project_iff (h : Word k d n a u) (three : 3 ∣ n) (pm : Function.Periodic m n) :
    project d K D a u m ↔ ∃ b, Fits K D n b u m := by
  constructor
  · rintro ⟨ok,box⟩
    obtain ⟨f,per,total,hf⟩ := box_iff.mp box
    obtain ⟨j,rfl⟩ := three
    have nj : 3 ≤ 3*j := by have := h.pos;omega
    have pf : Function.Periodic f (3*j) := by simpa [mul_comm] using per.nat_mul j
    let b (i : ℕ) := ((a i:ℤ)+f (i+1)).toNat
    have pb : Function.Periodic b (3*j) := by
      intro i;unfold b;rw [show i+3*j+1=i+1+3*j by omega,h.pa _,pf _]
    have eq (i : ℕ) : (b i:ℤ)=(a i:ℤ)+f (i+1) := by
      have pos := (hf (i+(3*j-2))).1
      rw [show i+(3*j-2)+2=i+3*j by omega,h.pa _] at pos
      have q := per (i+(3*j-2))
      rw [show i+(3*j-2)+3=i+1+3*j by omega,pf _] at q
      unfold low at pos
      unfold b;omega
    refine ⟨b,of_bands nj pb h.pu pm h.full ?_ ok ?_⟩
    · intro i
      have x := h.eq i
      have y := rotate per total (i+1)
      have e₀ := eq i
      have e₁ := eq (i+1)
      have e₂ := eq (i+2)
      rw [show i+1+2=i+2+1 by omega] at y
      omega
    intro i
    have e : (b (i+2):ℤ)=(a (i+2):ℤ)+f (i+3) := eq (i+2)
    rw [per i] at e
    have := hf i
    omega
  rintro ⟨b,g⟩
  obtain ⟨caps,ineq⟩ := bands g
  have per := displacement h g.1
  refine ⟨caps,box_iff.mpr ⟨fun i => (b (i+2):ℤ)-a (i+2),?_,?_,?_⟩⟩
  · intro i;exact per (i+2)
  · have e : a 2+a 3+a 4=d+u 3 := h.eq 2
    have p : b 2+b 3+b 4=D+u 3 := g.1.eq 2
    norm_num;omega
  intro i;have := ineq i;dsimp only;omega

theorem deficit (hr : 2 ≤ r) (hd : d=t*(3*r-1)) (h : Word (2*r) d n a u) :
    failed r t n a ↔ (∑ i ∈ range n, u i) < t*n := by
  have e := h.total
  have c : d+t=3*(r*t) := by
    rw [hd,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ 3*r)];ring
  have p := congrArg (· * n) c
  rw [add_mul,mul_assoc 3] at p
  unfold failed
  omega

theorem change_rank (hr : 2 ≤ r) (ht : 0 < t) (hd : d=t*(3*r-1))
    (hs : 2 ≤ s) (hd' : D=t*(3*s-1))
    (h : Word (2*r) d n a u) (bad : failed r t n a) (three : 3 ∣ n)
    (pm : Function.Periodic m n) (ok : project d (2*s) D a u m) :
    ¬Claim s D := by
  obtain ⟨b,g⟩ := (project_iff h three pm).mp ok
  exact g.1.refute hs ht hd' ((deficit hs hd' g.1).mpr ((deficit hr hd h).mp bad))

end E612.Odd.Phase
