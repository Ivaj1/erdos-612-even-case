import SeaCross
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

open Reef
def entry (r A B : Int) : Prop := ∀ X Y h N y z R p q w ξ κ,
    Below r A B X Y h N h → Window r Y X y z R p q w → p+q+w≤26 →
    Flow (level r) (reduc X) (reduc Y) ξ ξ κ →
    2*κ≤((2*h-tag r A B:Int):Rat)

def secured (r A B : Int) : Prop := ∀ L x y z R p q w I J,
  Road r Bank.upper A B x L I J → Window r L x y z R p q w → R≤z →
  bill (x-L) (z-R) (p+q+w-27)≤((2*I-tag r A B:Int):Rat)

def okFlow (r A B X Y h : Int) : Prop := ∀ ξ κ,
   Flow (level r) (reduc X) (reduc Y) ξ ξ κ → 2*κ≤((2*h-tag r A B:Int):Rat)

theorem descend (hr : 26≤r) (g : 1≤B) (v : entry r A B) : secured r A B := by
  intro L x y z R p q w I J t s a
  obtain ⟨X,Y,h,k,u,j,i,b,f,e,_⟩:=splitPath t
  obtain ⟨U,V,M,N,o,t0,t1,t2⟩:=Basin.lastPeak b f
  have d : L≤x := (Bank.ends t).2.1
  have h0 : okFlow r A B U V h ∨ (U=x ∧ V=L ∧ k=0 ∧ 27≤p+q+w) := by
    rcases t2 with ⟨rfl,rfl,rfl⟩|⟨_,_,_,_,_,_,win,low⟩
    · by_cases c : 27≤p+q+w
      · exact Or.inr ⟨rfl,rfl,rfl,c⟩
      exact Or.inl (fun _ _ => v _ _ _ _ _ _ _ _ _ _ _ _ t0 s (by omega))
    exact Or.inl (fun _ _ => v _ _ _ _ _ _ _ _ _ _ _ _ t0 win low)
  unfold bill
  rcases h0 with val|⟨rfl,rfl,rfl,h1⟩
  · have g1:=allStages t1
    rw [e]
    split
    · obtain ⟨ξ,ff⟩:=cut s.toStep (by omega) d a
      have :=val _ _ (.join g1 ff)
      grind
    · have e1 : reduc L≤reduc x := by have :=Rat.intCast_le_intCast.mpr d;unfold reduc;grind
      have :=val _ _ (.join g1 (.free (by grind : reduc x≤reduc x) (by grind) (by grind : reduc x≤reduc x)))
      have :=Rat.intCast_le_intCast.mpr (by omega : 0≤p+q+w-27)
      grind
  rw [ite_eq_right (by omega : ¬p+q+w-27<0)]
  have f0 : Bank.share (U-V) (z-R) (p+q+w-27) (2*h-tag r A B) := by
    by_cases q0 : Bank.share (U-V) (z-R) (p+q+w-27) (2*h-tag r A B)
    · exact q0
    have :=(noRefund hr g t0 s a q0).2
    unfold spare at this;omega
  unfold Bank.share at f0
  have :=Rat.intCast_le_intCast.mpr (by omega : -(p+q+w-27)≤2*I-tag r A B)
  grind

theorem once (s : Window r L x y z R p q w) (a : R≤z) (d : L≤x) (i : 0<x-L+z-R)
    (b : bill (x-L) (z-R) (p+q+w-27)≤(v:Rat)) : 0≤v+2*(p+q+w-27)+(z-R) := by
  have :=speed s
  have :=billSum (d:=x-L) (e:=z-R) (by omega) (by omega) (by omega) (p+q+w-27)
  have :=billBound (d:=z-R) (e:=x-L) (m:=p+q+w-27) (by omega) (by omega) (by omega) (by omega)
  apply Rat.intCast_le_intCast.mp;grind

theorem twicePaid (s : Window r L x y z R p q w) (a : R≤z) (d : L≤x) (i : 0<x-L+z-R)
    (b : bill (x-L) (z-R) (p+q+w-27)≤(v:Rat))
    (c : bill (z-R) (x-L) (p+q+w-27)≤(u:Rat)) : 0≤v+2*(p+q+w-27)+u := by
  have :=billSum (d:=x-L) (e:=z-R) (by omega) (by omega) (by omega) (p+q+w-27)
  apply Rat.intCast_le_intCast.mp;grind
end E612.Sea
