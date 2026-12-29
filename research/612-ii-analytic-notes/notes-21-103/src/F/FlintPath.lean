import FlintFold
namespace E612.Flint
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

variable {T : Prices}

theorem caps (s : band r A B) : 0≤((A-B:Int):Rat) ∧ 2*((A-B:Int):Rat)≤17*r := by
  unfold band at s
  have :=Rat.intCast_le_intCast.mpr s.1
  have :=Rat.intCast_le_intCast.mpr s.2;grind

theorem travel (h : Rule r T) (s : Road r (band r) A B C D M N) :
    mark r T (A-B:Int) (plane r A B) (C-D:Int) (plane r C D) (-37*(M:Rat)) := by
  induction s with
  | @stop A B a =>
    exact atomic h (caps a).1 (caps a).2 (caps a).1 (caps a).2 (by
      intro θ u i j;unfold both;grind)
  | @move L x y z R p q w C D M N a v t ih =>
    have b:=(Bank.ends t).1
    have d:=atomic h (caps a).1 (caps a).2 (caps b).1 (caps b).2 (h.step a b v)
    rw [show -37*((p+q+w-27+M:Int):Rat)= -37*((p+q+w-27:Int):Rat)+ -37*(M:Rat) by grind]
    exact join d ih

theorem spent (h : Rule r T) (s : openKey r A B b)
    (a : 0≤α) (c : 2*α≤17*r)
    (v : mark r T (A-B:Int) (plane r A B) α β τ) : 2*τ≤37*(b:Rat) := by
  obtain ⟨z,u,i,_,p,q⟩:=v
  have :=h.amount s u i;have :=h.endPay a c u
  rcases q with e|e
  · have :=h.direct s
    have :=(p (-10*(r:Rat)) (by grind)).2
    have :=Rat.intCast_le_intCast.mpr s.2.1
    grind
  grind

theorem bound (hr : 10000≤r) (h : Rule r T) : holds r := by
  intro A B C D u n b y z R p q w s t v j
  have f:=travel h t
  have g:=(Bank.ends t).2.1
  have :=Rat.intCast_le_intCast.mpr hr
  by_cases a : p+q+w≤26
  · have l:=atomic h (caps g).1 (caps g).2 (by grind) (by grind) (h.final g j v a)
    have :=spent h s (by grind) (by grind) (join f l)
    grind
  have :=spent h s (caps g).1 (caps g).2 f
  have :=Rat.intCast_le_intCast.mpr (by omega : 0≤p+q+w-27)
  unfold Sea.bill;split <;> first | omega | grind

def scalar (r : Int) := ∃ T : Prices, Rule r T
open HalfCore Harbor

theorem nineWords (hr : 10000≤r) (f : scalar r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*9*n≤HalfCore.total a 0 n := by
  obtain ⟨_,h⟩:=f
  exact Flint.nine hr (bound hr h) pos pa pu ha hu tr cc
end E612.Flint
