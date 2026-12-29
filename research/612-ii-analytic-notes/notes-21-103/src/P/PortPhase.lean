import PortField
namespace E612.Port
open Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


inductive Gains (r : Int) : Int → Int → Int → Int → Int → Prop where
| stop {x L : Int} : Gains r x L x L 0
| move {L x y z R p q w U V M : Int} (a : L≤x) (i : 28≤p+q+w)
    (s : Window r L x y z R p q w)
    (t : Gains r R z U V M) : Gains r x L U V (p+q+w-27+M)

theorem record (s : Gains r A B x L M) :
    0≤M ∧ 0≤slackT A B x L M ∧ 24*rail r A B≤24*rail r x L+67*slackT A B x L M := by
  induction s with
  | stop => unfold slackT;omega
  | move a i s t ih =>
    have :=paidStep s.toStep i
    unfold slackT at *;omega

def launch (r x L X Y H N : Int) : Prop :=
  L≤x ∧ Below r x L X Y H N H ∧ ∃ y z R p q w, Window r L x y z R p q w ∧ p+q+w≤27

theorem firstTurn (t : Below r A B X Y M N h) (e : M=h)
    (u : Window r Y X y z R p q w) (v : p+q+w≤26) :
    ∃ x L I, Gains r A B x L I ∧ launch r x L X Y (h-I) N := by
  induction t with
  | stop a b =>
    refine ⟨_,_,_,.stop, a,?_,_,_,_,_,_,_,u,by omega⟩
    rw [←e,Int.sub_zero];exact .stop a (by omega)
  | @move L x y' z' R' p' q' w' X Y m N h a b s t ih =>
    by_cases g : 28≤p'+q'+w'
    · obtain ⟨x0,L0,I,k,h0⟩:=ih (by omega) u
      refine ⟨_,_,_,.move a g s k,?_⟩
      rw [show max 0 (27-p'-q'-w')+N=N by omega,
          show h-(p'+q'+w'-27+I)=h-(p'+q'+w'-27)-I by omega]
      exact h0
    refine ⟨_,_,_,.stop,a,?_,_,_,_,_,_,_,s,by omega⟩
    exact shiftRoad (.move a b s t) (by omega) (by omega) rfl

theorem before (t : Below r A B X Y h N h)
    (u : Window r Y X y z R p q w) (v : p+q+w≤26) :
    ∃ x L I, Gains r A B x L I ∧ launch r x L X Y (h-I) N ∧
      0≤I ∧ I≤h ∧ 2*A+B≤2*x+L+25*I ∧
      24*rail r A B+67*(2*A+B-25*I)≤79*(2*x+L)+324*L := by
  obtain ⟨x,L,I,g,j⟩:=firstTurn t rfl u v
  obtain ⟨a,b,c⟩:=record g
  have :=(roof j.2.1).1
  have l : rail r x L≤x+14*L := by unfold rail;omega
  unfold slackT at b c
  exact ⟨_,_,_,g,j,a,by omega,by omega,by omega⟩
end E612.Port
