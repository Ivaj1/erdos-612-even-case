import LakeThree
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

def room (r A B C : Int) :=
  64≤r ∧ 45*r+56≤4*(A-24) ∧ A≤13*r ∧ r-2≤B-22 ∧
  A+7*B<21*r+35 ∧ 13*(r-1)<A+B-46 ∧ C<A-24 ∧ 5*A+16*B<16*(5*r+7)+125

theorem take (g : Road r Bank.upper A B C D M N) (e : C<A) (f : strip r A B)
    (b : gap r A B C D M≤22000) :
    ∃ U V I J W, Road r Bank.upper U V C D I J ∧
    A-12≤U ∧ U≤A ∧ B-11≤V ∧ V≤B ∧ 5544≤W ∧
    (W≤10912 → U=A-9 ∧ V=B-5 ∧ 16*(5*r+7)≤5*A+16*B) ∧
    W+gap r U V C D I=gap r A B C D M ∧ 0≤gap r U V C D I := by
  cases g with
  | stop => omega
  | @move L x y z R p q w C D M N _ s t =>
    have h := wingRoad t
    have d := firstMove s f (by unfold gap at b ⊢;omega)
    exact ⟨_,_,_,_,gap r A B R z (p+q+w-27),t,d.1,d.2.1,d.2.2.1,d.2.2.2.1,
      d.2.2.2.2.1,d.2.2.2.2.2,by unfold gap;omega,by unfold gap;omega⟩

theorem three (g : Road r Bank.upper A B C D M N) (e : room r A B C) :
    22000<gap r A B C D M := by
  unfold room at e
  by_cases b : gap r A B C D M≤22000
  · obtain ⟨U,V,I,J,W,t,h1,h2,h3,h4,h5,h6,h7,h8⟩ :=
      take g (by omega) (by unfold strip;omega) b
    obtain ⟨X,Y,a,d,K,l,g1,g2,g3,g4,g5,g6,g7,g8⟩ :=
      take t (by omega) (by unfold strip;omega) (by omega)
    obtain ⟨_,_,_,_,H,_,_,_,_,_,u,_,v,w⟩ :=
      take l (by omega) (by unfold strip;omega) (by omega)
    have := h6 (by omega)
    have := g6 (by omega)
    omega
  omega

theorem saved (h0 : Case 80 995 100 465 112 262 257 h 15 1637 268 251 5 16 5)
    (p0 : Road 80 Bank.upper 995 100 465 112 h N) : False := by
  have b := h0.miss
  have : Reef.tag 80 995 100=7 := by decide +kernel
  unfold Bank.share at b
  rw [this] at b
  have l := three p0 (by unfold room;decide +kernel)
  unfold gap income at l
  omega
end E612.Lake
