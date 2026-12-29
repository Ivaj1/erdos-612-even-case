import SeaWide
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


theorem relay {P : Int → Int → Int → Prop}
    (move : ∀ A B C D p q w k N, Stage r A B C D p q w k N → ∀ b, P A B b →
      funded r A B b ∨ P C D (b-2*k))
    (endAt : ∀ L x y z R p q w, Window r L x y z R p q w → L≤x → R≤z →
      ∀ b, P x L b → bill (x-L) (z-R) (p+q+w-27)≤(b:Rat))
    (t : P A B b) : funded r A B b := by
  intro C D k N o y z R p q w s u i
  induction s generalizing b with
  | stop v =>
    rw [Int.mul_zero,Int.sub_zero];exact endAt _ _ _ _ _ _ _ _ u v i b t
  | @move A B X Y C D p' q' w' k N I J o s a ih =>
    rcases move _ _ _ _ _ _ _ _ _ s b t with h|h
    · exact h _ _ _ _ _ _ _ _ _ _ _ (.move s a) u i
    rw [show b-2*(k+I)=b-2*k-2*I by omega]
    exact ih h u

theorem widePay (j : wide r A B) (h : 2*(A-B)≤7*b) : funded r A B b := by
  apply relay (P:=fun x L c => wide r x L ∧ 2*(x-L)≤7*c) _ _ ⟨j,h⟩
  · intro A B C D p q w k N s b t
    refine Or.inr ⟨wideStep s t.1,?_⟩
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s;omega
    obtain ⟨y,z,R,u,_⟩:=s.step
    have :=travel s (by omega) (seven u.toStep (by omega) s.start t.1);omega
  intro L x y z R p q w u a i b t
  exact finishBill (d:=7) u.toStep a i (by omega) (fun v => ⟨t.2,seven u.toStep v a t.1⟩) (by decide)

theorem cheap (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : wide r x L) : 15*(27-p-q-w)≤2*(4*(q-p)-(q-w)) := by
  have hp:=s.hp;have :=s.hr;have :=two s g j.1;have :=(lowTotal s (by omega)).1
  obtain ⟨_,_,a,b,u⟩:=upperClip s g
  have :=s.left
  unfold wide at j
  by_cases f : q=14
  · subst q
    by_cases a : p≥10
    · have :=u 1 4 18 2 (by decide) (by decide) (by omega) (by omega);omega
    by_cases b : p+w≤11
    · have :=u 1 1 11 3 (by decide) (by decide) (by omega) (by omega)
      by_cases c : p≤5
      · have :=u 1 0 5 3 (by decide) (by decide) (by omega) (by omega);omega
      have :=u 1 4 26 3 (by decide) (by decide) (by omega) (by omega);omega
    omega
  by_cases a : q=15
  · subst q
    by_cases i : p+w≤8
    · have :=u 1 1 8 7 (by decide) (by decide) (by omega) (by omega);omega
    by_cases c : p≤5
    · omega
    by_cases d : p+w=9
    · have :=u 1 4 18 6 (by decide) (by decide) (by omega) (by omega);omega
    omega
  by_cases v : 2*q-p-w<10*(27-p-q-w)
  · have :=seven s g i (by unfold wide;omega)
    omega
  omega
end E612.Sea
