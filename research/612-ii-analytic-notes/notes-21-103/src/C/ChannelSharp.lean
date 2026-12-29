import ChannelBuild
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

open HalfCore (per Checks)
open Boxes (Forms)
variable {i n : Nat} {h k C D K a0 b0 : Int}

variable {f : Nat → Row}

theorem markRow (u : (f i).l+(f i).x+9<14*r) :
    light r (seq f) (3*i) := by
  have := unfoldRows f i;unfold light;omega

theorem labels (f : Nat → Row) (i : Nat) :
    inc f (3*i+1)=(f i).p ∧ inc f (3*i+2)=(f i).q ∧ inc f (3*i+3)=(f (i+1)).v := by
  have := unfoldRows f i;have := unfoldRows f (i+1)
  rw [show 3*i+3=3*(i+1) by omega];omega

theorem markRun (v : Plan r n C D K) (a : i≤n+1) :
    light r (seq (repeatRows (n+2) (run r C D n))) (3*i) := by
  apply markRow
  unfold repeatRows;rw [Nat.mod_eq_of_lt (show i<n+2 by omega)]
  have hr:=v.hr;have :=v.c;have :=v.low;have :=v.high
  by_cases h : i≤n
  · have j := view (r:=r) (C:=C) (D:=D) h;have := first v h;omega
  simp [run,show ¬i<n by omega,show i≠n by omega,endRow];omega

theorem labelRun (v : Plan r n C D K) (a : i≤n) :
    (i<n → level (inc (repeatRows (n+2) (run r C D n))) (3*i)= -1) ∧
    (i=n → entry (inc (repeatRows (n+2) (run r C D n))) (3*i)) := by
  have j := labels (repeatRows (n+2) (run r C D n)) i
  unfold repeatRows at j ⊢
  rw [Nat.mod_eq_of_lt (show i<n+2 by omega),Nat.mod_eq_of_lt (show i+1<n+2 by omega)] at j
  unfold entry level
  by_cases l : i<n
  · have u := view (r:=r) (C:=C) (D:=D) (show i+1≤n by omega)
    have g : (run r C D n (i+1)).v=1 := by rw [u.2.2.1];simp [front]
    rw [g,show run r C D n i=drop r (ll D n i) (xx C n i) (front C D n i) by simp [run,l]] at j
    simp only [drop] at j
    omega
  have : i=n := by omega
  subst i
  rw [show run r C D n n=lift r D C (front C D n n) by simp [run],
      show run r C D n (n+1)=endRow r D C (ll D n 0) by simp [run];intro;omega] at j
  simp only [lift,endRow] at j
  omega

theorem assemble {i : Nat} (v : Plan r n C D K) (a : i≤n) :
    Trace r (seq (repeatRows (n+2) (run r C D n))) (inc (repeatRows (n+2) (run r C D n)))
      (3*i) (1+(i:Int)-n) := by
  have j := labelRun v a
  by_cases l : i=n
  · rw [show 1+(i:Int)-n=1 by omega]
    apply Trace.stop (markRun v (by omega)) _ (j.2 l)
    rw [show 3*i+3=3*(i+1) by omega]
    exact markRun v (by omega)
  have k := assemble (i:=i+1) v (show i+1≤n by omega)
  rw [show 3*(i+1)=3*i+3 by omega] at k
  have u := Trace.go (markRun v (show i≤n+1 by omega)) k
  rw [j.1 (by omega),show -1+(1+((i+1:Nat):Int)-n)=1+(i:Int)-n by omega] at u
  exact u
termination_by n-i
decreasing_by omega

theorem sharp (k0 : 0≤k) : ExistsTrace r k ↔ Coin (r-674-336*k) := by
  refine ⟨necessary k0,?_⟩
  intro h
  let n := k.toNat+1
  have en : (n:Int)=k+1 := by unfold n;omega
  have coin : Coin (r-188-14*(12+15*(n:Int))-18*(7*(n:Int)-1)) := by
    rw [show r-188-14*(12+15*(n:Int))-18*(7*(n:Int)-1)=r-674-336*k by omega];exact h
  obtain ⟨C,D,K,a,b,g,j,f⟩ := layout coin
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  have p : Plan r n C D K := ⟨by omega,a,b,g,by omega,by omega⟩
  exact ⟨_,_,_,_,_,repeatWord p,assemble p (show 0≤n by omega),by omega⟩
end E612.Channel
