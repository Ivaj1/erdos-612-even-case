import ChannelSharp
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

open HalfCore (per Checks)
open Boxes (Forms)
variable {i n : Nat} {h k C D K a0 b0 : Int}

def path3 (r C D : Int) (i : Nat) : Row :=
  if i=0 then lift r D C (D+1+(C+12)) else if i=1 then drop r D C 1 else endRow r (D+7) (C-15) (D+1)

theorem smallCircle (hr : 188≤r) (c : C=r-8+12*D) (b : r+4≤2*D) (e : 2*D≤r+5)
    (h : C≤9*K) (j : 7*K≤5*r+D) :
    Word r 9 (seq (repeatRows 3 (path3 r C D))) (inc (repeatRows 3 (path3 r C D))) := by
  refine circle (n:=3) (g:=path3 r C D) (by omega) (by decide) ?_ ?_
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · change Joined r (lift r D C (D+1+(C+12))) (drop r D C 1)
      exact liftJoin hr (by omega) c b e ⟨rfl,rfl,rfl,by change (9:Int)≤9;omega,by omega⟩
    change Joined r (drop r D C 1) (endRow r (D+7) (C-15) (D+1))
    exact dropJoin hr (by decide) (by omega) (by omega) (by omega) (by omega) h j
      ⟨rfl,rfl,rfl,by simp only [endRow];omega,by omega⟩
  change Joined r (endRow r (D+7) (C-15) (D+1)) (lift r D C (D+1+(C+12)))
  refine turn (u1:=lift r D C (D+1+(C+12))) hr (by omega) (by omega) ?_ ?_ rfl (by change (9:Int)≤14;omega) ?_
  all_goals simp only [lift,degree];omega

theorem touchSharp : ExistsTouch r ↔ Coin (r-188) := by
  refine ⟨touchNeed,?_⟩
  intro h
  have hr : 188≤r := by obtain ⟨a,b,c,_,_,_,_⟩ := h;omega
  obtain ⟨C,D,K,c,l,u,a,b⟩ := layout (r:=r) (u:=0) (v:=0) (by simpa using h)
  have j := smallCircle (K:=K) hr c l u (by omega) (by omega)
  refine ⟨_,_,_,0,j,?_,?_,?_,?_,?_⟩
  · change C+12+(D+1)+9<14*r;omega
  · change C+D+9<14*r;omega
  · change C-15+(D+7)+9<14*r;omega
  · exact ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

def cost75 (v : Int) := 75*(v%2)
def base (v : Int) := cost75 v + 18*((2*(v-cost75 v))%7)

theorem criterion (v : Int) : Coin v ↔ base v≤v := by
  unfold base cost75
  constructor
  · intro h
    obtain ⟨a,b,c,_,_,_,_,_⟩ := make h
    have uc : v%2=c := by omega
    rw [uc]
    have v0 : (2*(v-75*c))%7 = b%7 := by omega
    rw [v0];omega
  intro h
  let c := v%2
  let b := (2*(v-75*c))%7
  let a := (v-75*c-18*b)/14
  refine ⟨a,b,c,?_,?_,?_,?_⟩ <;> simp only [a,b,c] <;> omega

theorem eventual (v : Int) (h : 170≤v) : Coin v := by
  by_cases j : v%2=0
  · have g := many (v/2) (by omega)
    rw [show 2*(v/2)=v by omega] at g;exact g
  have g := merge (many ((v-75)/2) (by omega)) (show Coin 75 from ⟨0,0,1,by decide,by decide,by decide,rfl⟩)
  rw [show 2*((v-75)/2)+75=v by omega] at g;exact g

theorem finalGap (k0 : 0≤k) :
    ExistsTrace (674+336*k) k ∧ ¬ExistsTrace (843+336*k) k ∧
    ∀ r, 844+336*k≤r → ExistsTrace r k := by
  refine ⟨(sharp k0).mpr ?_,?_,?_⟩
  · rw [show 674+336*k-674-336*k=0 by omega];exact nilCoin
  · intro v
    have u := (sharp k0).mp v
    rw [show 843+336*k-674-336*k=169 by omega,criterion] at u
    exact (by decide : ¬base 169≤169) u
  intro r hr
  exact (sharp k0).mpr (eventual _ (by omega))
end E612.Channel
