import LoonEnd
namespace E612.Loon
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}

theorem regular (s : Gate r L x y z R p q w) (i : 1≤m) (em : m=p+q+w-21)
    (extra : ¬(p=13 ∧ q=9 ∧ w=1 ∨ p=15 ∧ q=8 ∧ w=1))
    (bad : ¬(m=1 ∧ (q=9 ∧ w≤3 ∨ q=10 ∧ w=1))) :
    limb r R z ≤ limb r x L+440*(r*m+7-q) ∧
    arm r R z ≤ arm r x L+440*(r*m+7-q) := by
  have a:=rawLevels s;unfold rank at a
  have :=s.hp;have :=s.hw;have :=s.hr
  have h : reach r R z = reach r x L+2*(p-w) := by
    have :=s.lo; have :=s.hi; unfold reach;omega
  have v : max 0 (edge r R z)-max 0 (edge r x L)≤max 0 (q-w-11*(q-p)) := by
    have :=s.lo; have :=s.hi; unfold edge;omega
  have g : 2*p-2*w≤20*m ∧ 24*(2*p-2*w)≤20*(26*m+7-q) ∧
    4*(p-w)+max 0 (q-w-11*(q-p))≤40*m ∧
    23*(4*(p-w)+max 0 (q-w-11*(q-p)))≤40*(26*m+7-q) := by
    by_cases k : m=1
    · omega
    by_cases k0 : m≤3
    · omega
    omega
  have :=Int.mul_nonneg (show 0≤r-26 by omega) (show 0≤20*m-2*(p-w) by omega)
  have :=Int.mul_nonneg (show 0≤r-26 by omega) (show 0≤40*m-4*(p-w)-(max 0 (edge r R z)-max 0 (edge r x L)) by omega)
  unfold limb arm lower
  rw [h]
  grind

theorem gain (s : Gate r L x y z R p q w) (i : 1≤p+q+w-21) :
    grant r R z≤grant r x L+440*(r*(p+q+w-21)+7-q) := by
  have :=(slide s i).2
  by_cases b : p+q+w-21=1 ∧ (q=9 ∧ w≤3 ∨ q=10 ∧ w=1)
  · have d : edge r R z≤0 := by
      have :=s.hw;have :=s.hr;have :=s.hi;have :=s.lo;have :=s.e;have :=s.t;have :=s.hz
      have t : (q=9 ∧ p=12 ∧ w=1) ∨ (q=9 ∧ p=11 ∧ w=2) ∨
            (q=9 ∧ p=10 ∧ w=3) ∨ (q=10 ∧ p=11 ∧ w=1) := by omega
      unfold edge
      rcases t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
    have eq : arm r R z=lower r R z := by unfold arm;rw [show max 0 (edge r R z)=0 by omega];simp
    have a : lower r R z≤roof r R z := by unfold lower roof;omega
    unfold grant;omega
  by_cases u : p=13 ∧ q=9 ∧ w=1 ∨ p=15 ∧ q=8 ∧ w=1
  · have :=s.hw;have :=s.hr;have :=s.hi;have :=s.lo;have :=s.e;have :=s.t;have :=s.hz
    by_cases k : edge r R z≤0
    · have eq : arm r R z=lower r R z := by unfold arm;rw [show max 0 (edge r R z)=0 by omega];simp
      have a : lower r R z≤roof r R z := by unfold lower roof;omega
      unfold grant;omega
    have g : limb r R z ≤ lower r x L+440*(r*(p+q+w-21)+7-q) := by
      have h : 8*r≤x+L := by
        unfold edge at k
        rcases u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
      have :=Int.mul_nonneg (show 0≤r-13 by omega) (show 0≤3*39-3*r by omega)
      have b1 : (r-13)*(3*r-40)≤77*(r-13) := by grind
      have d : limb r R z-lower r x L=22*(reach r x L+2*(r-2)*(p-w))+(r-13)*(3*r-40) := by
        unfold limb lower reach;grind
      unfold reach at d
      rcases u with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
    have a : lower r x L≤roof r x L := by unfold lower roof;omega
    unfold grant;omega
  have :=regular s i rfl u b
  unfold grant;omega

theorem capped (hr : 26≤r) :
    grant r x L≤22*(r-1)*max 0 (reach r x L) := by
  have :=cap (x:=x) (L:=L) hr
  have : limb r x L ≤22*(r-1)*max 0 (reach r x L) := by
    have :=Int.mul_nonneg (show 0≤r-2 by omega) (show 0≤max 0 (reach r x L)-reach r x L by omega)
    unfold limb;grind
  unfold grant;omega

end E612.Loon
