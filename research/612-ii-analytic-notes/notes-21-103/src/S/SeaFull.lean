import SeaSwitch
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


open Reef HalfCore
def paidEntry (r A B : Int) : Prop := ∀ X Y h N y z R p q w,
    Below r A B X Y h N h → Window r Y X y z R p q w → p+q+w≤26 →
    (ticket r X Y (2*h-tag r A B) ∨ (wall r X Y ∧ 2*(X-Y)≤10*(2*h-tag r A B)) ∨
     funded r X Y (2*h-tag r A B))

theorem resolve (t : paidEntry r A B) (s : Below r A B X Y h N h)
    (u : Window r Y X y z R p q w) (a : p+q+w≤26) :
    funded r X Y (2*h-tag r A B) := by
  rcases t _ _ _ _ _ _ _ _ _ _ s u a with v|⟨j,l⟩|v
  · exact switchPay v
  · exact basic j l
  exact v

theorem secure (hr : 26≤r) (g : 1≤B) (v : paidEntry r A B) : secured r A B := by
  intro L x y z R p q w I J t s a
  obtain ⟨X,Y,h,k,u,j,i,b,f,e,_⟩:=splitPath t
  obtain ⟨U,V,M,N,o,t0,t1,t2⟩:=Basin.lastPeak b f
  have d : L≤x := (Bank.ends t).2.1
  have t3 : funded r U V (2*h-tag r A B) ∨ (U=x ∧ V=L ∧ k=0 ∧ 27≤p+q+w) := by
    rcases t2 with ⟨rfl,rfl,rfl⟩|⟨_,_,_,_,_,_,win,low⟩
    · by_cases c : 27≤p+q+w
      · exact Or.inr ⟨rfl,rfl,rfl,c⟩
      exact Or.inl (resolve v t0 s (by omega))
    exact Or.inl (resolve v t0 win low)
  rcases t3 with val|⟨rfl,rfl,rfl,h1⟩
  · rw [show 2*I-tag r A B=2*h-tag r A B-2*k by omega]
    exact val _ _ _ _ _ _ _ _ _ _ _ t1 s a
  unfold bill
  rw [ite_eq_right (by omega : ¬p+q+w-27<0)]
  have f0 : Bank.share (U-V) (z-R) (p+q+w-27) (2*h-tag r A B) := by
    by_cases q0 : Bank.share (U-V) (z-R) (p+q+w-27) (2*h-tag r A B)
    · exact q0
    have :=(noRefund hr g t0 s a q0).2
    unfold spare at this;omega
  unfold Bank.share at f0
  have :=Rat.intCast_le_intCast.mpr (by omega : -(p+q+w-27)≤2*I-tag r A B)
  grind


def everyPeak (r : Int) := ∀ A B, 1≤A → 1≤B → sector r A B → paidEntry r A B

open Harbor Link
variable {n : Nat} {a u : Harbor.Seq}

theorem assembly (hr : 26≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (ok : everyPeak r) : r*9*n≤HalfCore.total a 0 n := by
  have hl : 16≤r := by omega
  have w := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have s : Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),hl,ha,fun _ => hu _,fun i => by have := tr i;omega,w.pair⟩
  apply Reef.nine hl pos pa pu ha hu tr cc
  intro i k hn v b h e
  have x := reached h b
  apply account s cc b h (secure hr (ha _) (ok _ _ (ha _) (ha _) b))
  apply secure hr (ha _)
  apply ok _ _ (ha _) (ha _)
  unfold chooseMark sector at x;unfold sector;omega
end E612.Sea
