import RungGain
namespace E612.Rung
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def reserve (r x L b : Int) := Crest.zone r x L ∧ 117*r≤8*(x+4*L)+44*b
def middle (r x L b : Int) := reserve r x L b ∧ 60*(x-L)+r≤330*b
def high (r x L b : Int) := reserve r x L b ∧ 4*(x-L)+3*r≤38*b

theorem update (s : Stage r A B C D p q w k N) (t : reserve r A B b) :
    reserve r C D (b-2*k) := by
  have :=gain s t.1;have :=t.2
  exact ⟨(Crest.keep s t.1).1,by omega⟩

theorem small (s : Step r L x y z R p q w) (a : L≤x) (v : p+q+w≤26)
    (t : middle r x L b) (e : 2*q-p-w<11*(27-p-q-w)) : x-L≤5*b := by
  have d:=(Crest.fast s v a t.1.1).2 (by omega)
  have f:=t.1.2;have l:=t.2
  have :=s.hr;have :=s.hp;have :=s.hw;have :=s.left
  have h : q=15 ∧ p+w=10 := by omega
  obtain ⟨rfl,j⟩:=h
  obtain ⟨_,_,_,_,u⟩:=upperClip s v
  by_cases c : p≤5
  · have :=u 1 0 5 5 (by omega) (by omega) (by omega) (by omega);omega
  have :=u 21 29 242 5 (by omega) (by omega) (by omega) (by omega);omega

theorem midPay (t : middle r A B b) : funded r A B b := by
  apply relay (P:=middle r) _ _ t
  · intro A B C D p q w k N s b t
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s;have :=t.2;exact Or.inr ⟨update s t.1,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases e : 11*(27-p-q-w)≤2*q-p-w
    · have :=Sea.travel s (by omega) e
      have :=t.2;exact Or.inr ⟨update s t.1,by omega⟩
    exact Or.inl (Crest.finish10 t.1.1 (small u.toStep s.start (by omega) t (by omega)))
  intro L x y z R p q w u a i b t
  have :=t.2;have :=u.hr
  by_cases v : p+q+w≤26 ∧ 2*q-p-w<11*(27-p-q-w)
  · have :=small u.toStep a v.1 t v.2
    exact finishBill (d:=10) u.toStep a i (by omega) (fun j=>⟨by omega,(Crest.fast u.toStep j a t.1.1).1⟩) (by decide)
  exact finishBill (d:=11) u.toStep a i (by omega) (fun j=>⟨by omega,by omega⟩) (by decide)
end E612.Rung
