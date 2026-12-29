import ChannelNose
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

variable {C D X Y h k : Int}

def IntegerSide (r x L p q w : Int) :=
  p=9 → q=16 → w=1 → ∃ K : Int, x≤9*K ∧ 7*K≤5*r+L

/-- A nonempty chain of steps, with the last step (14,13,1).
    Only the integer contact at the input to (9,16,1) is needed. -/
inductive Ends (r : Int) : Int → Int → Int → Int → Int → Prop where
  | last {L x y z R : Int} (s : Window 9 r L x y z R 14 13 1) : Ends r x L R z 1
  | more {L x y z R p q w C D h : Int} (s : Window 9 r L x y z R p q w)
      (i : IntegerSide r x L p q w) (tail : Ends r R z C D h) :
      Ends r x L C D (p+q+w-27+h)

theorem border (v : Ends r x L C D h) :
    16≤r ∧ r-8≤C-12*D ∧ 14*r+44≤C+14*D ∧ 6*r+12≤C-2*D ∧ 89*r+188≤14*C-18*D := by
  induction v with
  | last s => exact ⟨s.hr,trigger s⟩
  | more s _ _ u => exact u

def diff (x L C D : Int) := 14*(x-C)+18*(D-L)

theorem floorCost (v : Ends r x L C D h) :
    0≤(x-2*L)-(C-2*D)+3*h ∧ 8≤diff x L C D+23*h := by
  induction v with
  | last s =>
    have := unit s rfl
    unfold diff;omega
  | more s _ _ u =>
    have := unit s rfl
    unfold diff at *;omega

theorem prior (s : Window 9 r L x y z R p q w) (g : p+q+w<27)
    (i : IntegerSide r x L p q w) (tail : Ends r R z C D h)
    (j : p+q+w-27+h<5) : p=9 ∧ q=16 ∧ w=1 := by
  have := border tail
  have u := floorCost (Ends.more s i tail)
  unfold diff at u
  have := splitLoss s g
  omega

theorem evenPay (h : 96≤diff x L C D+336*m-486) :
    Coin (diff x L C D+336*m-486) := by
  unfold diff at *
  have := many (7*(x-C)+9*(D-L)+168*m-243) (by omega)
  rw [show 14*(x-C)+18*(D-L)+336*m-486=2*(7*(x-C)+9*(D-L)+168*m-243) by omega]
  exact this

theorem payStep (s : Window 9 r L x y z R p q w)
    (i : IntegerSide r x L p q w) (tail : Ends r R z C D h)
    (a : Coin (diff R z C D+336*h-486)) :
    Coin (diff x L C D+336*(p+q+w-27+h)-486) := by
  by_cases b : 5≤p+q+w-27+h
  · apply evenPay
    have := floorCost (Ends.more s i tail);omega
  by_cases l : p+q+w<27
  · obtain ⟨rfl,rfl,rfl⟩ := prior s l i tail (by omega)
    have :=s.left;have :=s.right
    rw [show diff x L C D+336*(9+16+1-27+h)-486=diff R z C D+336*h-486 by unfold diff;omega]
    exact a
  have h' : 96≤diff x L R z+336*(p+q+w-27) := by
    have := unit s rfl;unfold diff;omega
  have d := many (7*(x-R)+9*(z-L)+168*(p+q+w-27)) (by unfold diff at h';omega)
  rw [show diff x L C D+336*(p+q+w-27+h)-486 =
    2*(7*(x-R)+9*(z-L)+168*(p+q+w-27))+(diff R z C D+336*h-486) by unfold diff;omega]
  exact merge d a

theorem transport (v : Ends r x L C D h) : Coin (diff x L C D+336*h-486) := by
  induction v with
  | @last L x y z R s =>
    have :=s.left;have :=s.right
    rw [show diff x L R z+336*(1:Int)-486=0 by unfold diff;omega]
    exact nilCoin
  | more s i tail a => exact payStep s i tail a

theorem coins336 (h : 0≤k) : Coin (336*k) :=
  ⟨24*k,0,0,by omega,by omega,by omega,by omega⟩

theorem balance (v : Ends r x L C D h) (non : h≤0) :
    Coin (r-674+336*h) := by
  induction v with
  | last s => omega
  | @more L x y z R p q w C D h s i tail ih =>
    by_cases l : p+q+w<27
    · obtain ⟨rfl,rfl,rfl⟩ := prior s l i tail (by omega)
      obtain ⟨K,b,j⟩ := i rfl rfl rfl
      have bd := border tail
      have f := exactSlack b j bd.2.1 bd.2.2.1
      have g := transport (Ends.more s i tail)
      unfold diff at g
      rw [show r-674+336*(9+16+1-27+h)=
        r-188-14*(x-C)-18*(D-L)+(14*(x-C)+18*(D-L)+336*(9+16+1-27+h)-486) by omega]
      exact merge f g
    rw [show r-674+336*(p+q+w-27+h)=336*(p+q+w-27)+(r-674+336*h) by omega]
    exact merge (coins336 (by omega)) (ih (by omega))

theorem need (v : Ends r x L C D h) (k0 : 0≤k) (u0 : h≤ -k) : Coin (r-674-336*k) := by
  rw [show r-674-336*k=(r-674+336*h)+336*(-k-h) by omega]
  exact merge (balance v (by omega)) (coins336 (by omega))

theorem positive (v : Ends r x L C D h) (small : r<1010) : 0≤h := by
  by_cases h0 : h<0
  · obtain ⟨a,b,j,_,_,_,_⟩ := need v (k:=1) (by decide) (by omega)
    omega
  omega
end E612.Channel
