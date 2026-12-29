import RungSlow
namespace E612.Rung
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem carry (s : Stage r A B C D p q w k N) (t : high r A B b) (v : 0<k)
    (e : 2*q-p-w<19*(27-p-q-w))
    (d : 4*((A-B)+19*(27-p-q-w)-(2*q-p-w))+3*r≤38*b) :
    high r C D (b-2*k) := by
  have :=Lake.first s
  obtain ⟨i,j⟩:=Lake.ratio s
  have :=Int.mul_nonneg (show 0≤19*(27-p-q-w)-(2*q-p-w) by omega)
    (show 0≤27-p-q-w-k by omega)
  refine ⟨update s t.1,?_⟩
  apply Int.le_of_mul_le_mul_left _ (by omega : 0<27-p-q-w)
  have :=Int.mul_le_mul_of_nonneg_left d (by omega : 0≤27-p-q-w)
  grind

theorem highPay (t : high r A B b) : funded r A B b := by
  apply relay (P:=high r) _ _ t
  · intro A B C D p q w k N s b t
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s;have :=t.2;exact Or.inr ⟨update s t.1,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases e : 19*(27-p-q-w)≤2*q-p-w
    · have :=Sea.travel s (by omega) e
      have :=t.2;exact Or.inr ⟨update s t.1,by omega⟩
    rcases change u.toStep s.start (by omega) t (by omega) with f|f
    · exact Or.inl (midPay f)
    exact Or.inr (carry s t (by omega) (by omega) f)
  intro L x y z R p q w u a i b t
  have :=t.2;have :=u.hr
  by_cases v : p+q+w≤26 ∧ 2*q-p-w<19*(27-p-q-w)
  · rcases change u.toStep a v.1 t v.2 with f|f
    · simpa only [Int.mul_zero,Int.sub_zero] using midPay f _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
    have :=(Crest.fast u.toStep v.1 a t.1.1).2 v.2
    have :=u.left;have :=u.right
    by_cases j : q≤16
    · exact finishBill (d:=10) u.toStep a i (by omega) (fun l=>⟨by omega,(Crest.fast u.toStep l a t.1.1).1⟩) (by decide)
    exact finishBill (d:=13) u.toStep a i (by omega) (fun l=>⟨by omega,by omega⟩) (by decide)
  exact finishBill (d:=19) u.toStep a i (by omega) (fun j=>⟨by omega,by omega⟩) (by decide)
end E612.Rung
