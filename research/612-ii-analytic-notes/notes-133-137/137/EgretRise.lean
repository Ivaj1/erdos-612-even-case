import EgretSlide
namespace E612.Egret
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
variable {r L x y z R p q w m : Int}

theorem linear {r u m q : Int} (i : 13*u≤40*(16*m+7-q))
    (j : 0≤(r-16)*(40*m-u)) : (r-3)*u≤40*(r*m+7-q) := by grind

theorem gain (s : Gate r L x y z R p q w) (i : 1≤p+q+w-21) :
    grant r R z≤grant r x L+440*(r*(p+q+w-21)+7-q) := by
  have :=(slide s i).2
  by_cases b : p+q+w-21=1 ∧ (q=9 ∧ w≤3 ∨ q=10 ∧ w=1)
  · have d : edge r R z≤0 := by
      have :=s.hw;have :=s.hr;have :=s.hi;have :=s.lo;have :=s.e;have :=s.t;have :=s.hz;have :=s.start
      have t : (q=9 ∧ p=12 ∧ w=1) ∨ (q=9 ∧ p=11 ∧ w=2) ∨
            (q=9 ∧ p=10 ∧ w=3) ∨ (q=10 ∧ p=11 ∧ w=1) := by omega
      unfold edge
      rcases t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
    have eq : lift r R z=lower r R z := by unfold lift;rw [show bonus r R z=0 by unfold bonus;omega];simp
    have a : lower r R z≤roof r R z := by unfold lower roof;omega
    unfold grant;omega
  have n:=rawLevels s; unfold rank at n
  have :=s.hp;have :=s.hw;have :=s.hr;have :=s.hi;have :=s.lo
  let u := 4*(p-w)+bonus r R z-bonus r x L
  let m := p+q+w-21
  have g : u ≤ 40*m ∧ 13*u ≤ 40*(16*m+7-q) := by
    have h : bonus r R z-bonus r x L≤min 16 (max 0 (q-w-11*(q-p))) := by
      unfold bonus edge;omega
    unfold u m
    by_cases l : p+q+w=22
    · omega
    omega
  have t:=Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤40*m-u by omega)
  have h : lift r R z≤lift r x L+440*(r*(p+q+w-21)+7-q) := by
    have l : reach r R z=reach r x L+2*(p-w) := by unfold reach;omega
    have b0 : (r-3)*u≤40*(r*m+7-q) := linear g.2 t
    have e : lift r R z-lift r x L=11*((r-3)*u) := by
      unfold lift lower u;rw [l]
      grind
    change lift r R z≤lift r x L+440*(r*m+7-q)
    omega
  unfold grant;omega
end E612.Egret
