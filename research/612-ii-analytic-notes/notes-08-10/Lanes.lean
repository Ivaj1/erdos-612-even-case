import Std
/-! An incompatibility for local prices that separate the two widths. -/
namespace E612.Obstruction
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false
variable {r k t a b c q p w x z i j M : Int} {F : Int → Int}

def cnt (x p : Int) := (x+p-1)/p

def Scale (r t : Int) := (r=200 ∧ t=1) ∨ (100≤t ∧ 200*t-199≤r ∧ r≤200*t)

def Pocket (r q p w x z : Int) :=
  1≤p ∧ p<q ∧ 1≤w ∧ w<q ∧ 14≤q ∧ q≤17 ∧
  1≤x-(q-w) ∧ 1≤z-(q-p) ∧ x≤9*(r-1) ∧ z≤9*(r-1) ∧
  cnt (27*r-9+q-x-z) q + max (cnt x p) (cnt z w) ≤ 2*r

def InnerLaw (F : Int → Int) (r M : Int) :=
  ∀ q p w x z, Pocket r q p w x z →
    (27-q-p-w)*M ≤ F x-F (x-(q-w))+F z-F (z-(q-p))

theorem run (law : InnerLaw F r M) (hn : 0≤k)
    (fit : ∀ i, 1≤i → i≤k → Pocket r q p w (x+(q-w)*i) (z+(q-p)*i)) :
    k*(27-q-p-w)*M ≤ F (x+(q-w)*k)-F x+F (z+(q-p)*k)-F z := by
  suffices h : ∀ n : Nat, (n:Int)≤k →
      n*(27-q-p-w)*M ≤ F (x+(q-w)*(n:Int))-F x+F (z+(q-p)*(n:Int))-F z by
    simpa only [Int.toNat_of_nonneg hn] using h k.toNat (by omega)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro he
    have l := ih (by omega)
    have s := law _ _ _ _ _ (fit (n+1) (by omega) (by omega))
    rw [show x+(q-w)*(n+1)-(q-w)=x+(q-w)*n by grind,
      show z+(q-p)*(n+1)-(q-p)=z+(q-p)*n by grind] at s
    rw [show ((n+1:Nat):Int)=(n:Int)+1 by omega]
    grind

theorem lanes (h : Scale r t) (law : InnerLaw F r M) :
    160*t*M ≤ 2*(F (1429*t)-F (125*t)) := by
  have ht : 1≤t := by unfold Scale at *; omega
  have r0 := run (q:=16) (p:=2) (w:=2) (x:=125*t) (z:=125*t)
    (k:=2*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with h|h <;> omega)
  rw [show 125*t+(16-2)*(2*t)=153*t by omega] at r0
  have r1 := run (q:=15) (p:=3) (w:=3) (x:=153*t) (z:=153*t)
    (k:=3*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with h|h <;> omega)
  rw [show 153*t+(15-3)*(3*t)=189*t by omega] at r1
  have r2 := run (q:=16) (p:=3) (w:=3) (x:=189*t) (z:=189*t)
    (k:=8*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with h|h <;> omega)
  rw [show 189*t+(16-3)*(8*t)=293*t by omega] at r2
  have r3 := run (q:=15) (p:=4) (w:=4) (x:=293*t) (z:=293*t)
    (k:=3*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with h|h <;> omega)
  rw [show 293*t+(15-4)*(3*t)=326*t by omega] at r3
  have r4 := run (q:=17) (p:=3) (w:=3) (x:=326*t) (z:=326*t)
    (k:=3*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with h|h <;> omega)
  rw [show 326*t+(17-3)*(3*t)=368*t by omega] at r4
  have r5 := run (q:=16) (p:=4) (w:=4) (x:=368*t) (z:=368*t)
    (k:=10*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with h|h <;> omega)
  rw [show 368*t+(16-4)*(10*t)=488*t by omega] at r5
  have r6 := run (q:=15) (p:=5) (w:=5) (x:=488*t) (z:=488*t)
    (k:=10*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with h|h <;> omega)
  rw [show 488*t+(15-5)*(10*t)=588*t by omega] at r6
  have r7 := run (q:=17) (p:=4) (w:=4) (x:=588*t) (z:=588*t)
    (k:=2*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with ⟨rfl,rfl⟩|h
      · by_cases f0 : i=2
        · subst i; decide
        by_cases f1 : i=1
        · subst i; decide
        all_goals omega
      · omega)
  rw [show 588*t+(17-4)*(2*t)=614*t by omega] at r7
  have r8 := run (q:=16) (p:=5) (w:=5) (x:=614*t) (z:=614*t)
    (k:=10*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with h|h <;> omega)
  rw [show 614*t+(16-5)*(10*t)=724*t by omega] at r8
  have r9 := run (q:=15) (p:=6) (w:=6) (x:=898*t) (z:=898*t)
    (k:=30*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with ⟨rfl,rfl⟩|h
      · by_cases f0 : i=30
        · subst i; decide
        by_cases f1 : i=29
        · subst i; decide
        by_cases f2 : i=28
        · subst i; decide
        by_cases f3 : i=27
        · subst i; decide
        by_cases f4 : i=26
        · subst i; decide
        by_cases f5 : i=25
        · subst i; decide
        by_cases f6 : i=24
        · subst i; decide
        by_cases f7 : i=23
        · subst i; decide
        all_goals omega
      · omega)
  rw [show 898*t+(15-6)*(30*t)=1168*t by omega] at r9
  have f := run (q:=14) (p:=8) (w:=5) (x:=1168*t) (z:=724*t)
    (k:=29*t) law (by omega) (by
      intro i l e
      unfold Pocket cnt
      rcases h with ⟨rfl,rfl⟩|h
      · by_cases f0 : i=29
        · subst i; decide
        by_cases f1 : i=28
        · subst i; decide
        by_cases f2 : i=27
        · subst i; decide
        by_cases f3 : i=26
        · subst i; decide
        by_cases f4 : i=25
        · subst i; decide
        by_cases f5 : i=24
        · subst i; decide
        by_cases f6 : i=23
        · subst i; decide
        by_cases f7 : i=22
        · subst i; decide
        all_goals omega
      · omega)
  rw [show 1168*t+(14-5)*(29*t)=1429*t by omega,
      show 724*t+(14-8)*(29*t)=898*t by omega] at f
  grind
end E612.Obstruction
