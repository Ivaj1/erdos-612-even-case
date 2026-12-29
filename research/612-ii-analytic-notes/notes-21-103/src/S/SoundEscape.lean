import SoundBound
namespace E612.Sound
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


open Reef HalfCore Harbor

def region (r x L b : Int) : Prop :=
  r-9≤b ∧ 71*r≤80*b ∧ 12*r≤x+10*L ∧ 41*(r-b)≤9*(x+10*L-12*r)

def shielded (r x L b : Int) : Prop :=
  ticket r x L b ∨ (wall r x L ∧ 2*(x-L)≤10*b) ∨ (wide r x L ∧ 2*(x-L)≤7*b) ∨
    middle r x L b ∨ ticket3 r x L b ∨ region r x L b

theorem protectedPay (c : checkpoint2) (s : Window r L x y z R p q w)
    (u : p+q+w≤26) (h : shielded r x L b) : funded r x L b := by
  rcases h with t|⟨j,l⟩|⟨j,l⟩|t|t|⟨i,j,k,l⟩
  · exact switchPay t
  · exact basic j l
  · exact widePay j l
  · exact midPay t
  · exact sweep t
  exact near c s.hr (size s.toStep u).2.2.1 i j k l

def escape (r : Int) : Prop :=
    ∃ A B X Y h N y z R p q w, 1≤A ∧ 1≤B ∧ sector r A B ∧
    Below r A B X Y h N h ∧ Window r Y X y z R p q w ∧ p+q+w≤26 ∧
    ¬shielded r X Y (2*h-tag r A B) ∧ ¬funded r X Y (2*h-tag r A B)

theorem coverAll (c : checkpoint2) (h : ¬escape r) : everyPeak r := by
  intro A B i j k X Y a N y z R p q w t u v
  apply Or.inr;apply Or.inr
  by_cases b : shielded r X Y (2*a-tag r A B)
  · exact protectedPay c u v b
  by_cases g : funded r X Y (2*a-tag r A B)
  · exact g
  exact False.elim (h ⟨_,_,_,_,_,_,_,_,_,_,_,_,i,j,k,t,u,v,b,g⟩)

variable {n : Nat} {a u : Harbor.Seq}

theorem outside (hr : 26≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (c : checkpoint2) (d : HalfCore.total a 0 n<r*9*n) : escape r := by
  by_cases f : escape r
  · exact f
  have :=assembly hr pos pa pu ha hu tr cc (coverAll c f)
  omega
end E612.Sound
