import SeaFirst
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def ticket3 (r x L b : Int) :=
  wide r x L ∧ 2*(x-L)≤19*b ∧ 104*(83*r-223)≤5*front r x L+4160*b

theorem inner (s : Step r L x y z R p q w) (i : L≤x) (g : p+q+w≤26)
    (v : 2*q-p-w<19*(27-p-q-w)) (t : ticket3 r x L b) : middle r x L b := by
  obtain ⟨j,l,n⟩:=t
  have :=surface83 s g i j v
  have :=j.2.2;have :=s.hr
  unfold front stock15 at n
  exact ⟨j,by omega,by omega⟩

theorem sweep (h : ticket3 r A B b) : funded r A B b := by
  apply relay (P:=ticket3 r) _ _ h
  · intro A B C D p q w k N s b t
    have :=Lake.first s
    by_cases v : k=0
    · obtain ⟨j,l,e⟩:=t
      have :=Lake.order s
      have :=(limit4 s j.1 j.2.1).1
      unfold front stock15 at e
      exact Or.inr ⟨wideStep s j,by omega,by unfold front stock15;omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases c : 19*(27-p-q-w)≤2*q-p-w
    · obtain ⟨j,l,e⟩:=t
      have :=travel s (by omega) c
      have :=advance s (by omega) j c
      exact Or.inr ⟨wideStep s j,by omega,by omega⟩
    exact Or.inl (midPay (inner u.toStep s.start (by omega) (by omega) t))
  intro L x y z R p q w u a i b t
  by_cases v : p+q+w≤26 ∧ 2*q-p-w<19*(27-p-q-w)
  · have h:=midPay (inner u.toStep a v.1 v.2 t)
    have :=h _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
    simpa using this
  have l:=t.2.1
  exact finishBill (d:=19) u.toStep a i (by omega) (fun d => ⟨l,by omega⟩) (by decide)
end E612.Sea
