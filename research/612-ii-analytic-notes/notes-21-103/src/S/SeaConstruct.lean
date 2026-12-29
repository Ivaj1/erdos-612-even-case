import SeaPlan
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def trimmed (κ i j l e f g : Rat) :=
    e=min κ i ∧ f=min κ j ∧ g=min κ l

theorem part1 (h : Plan ρ ξ η i j l o) (t : trimmed κ i j l e f g)
    (b : 0≤κ) (c : κ≤o) (s : (η+5*e)≤(ξ-14*e)) :
    Flow ρ ξ η (ξ-14*e) (η+5*e) e := by
  have :=h.ord
  have :=h.t1;have :=h.p1
  unfold level15 at *
  unfold trimmed at t
  simp only [Rat.min_def] at t
  apply emit (p:=10) (q:=15) (by constructor <;> decide) (by decide)
  · grind
  · exact s
  · grind
  · grind
  · unfold left;grind
  · unfold left;grind

theorem part2 (h : Plan ρ ξ η i j l o) (t : trimmed κ i j l e f g)
    (b : 0≤κ) (c : κ≤o) (s : (η+7*f-2*e)≤(ξ-15*f+e)) :
    Flow ρ (ξ-14*e) (η+5*e) (ξ-15*f+e) (η+7*f-2*e) (f-e) := by
  have :=h.ord
  have :=h.t2;have :=h.p2
  unfold level16 at *
  unfold trimmed at t
  simp only [Rat.min_def] at t
  apply emit (p:=9) (q:=16) (by constructor <;> decide) (by decide)
  · grind
  · exact s
  · grind
  · grind
  · unfold left;grind
  · unfold left;grind

theorem part3 (h : Plan ρ ξ η i j l o) (t : trimmed κ i j l e f g)
    (b : 0≤κ) (c : κ≤o) (s : (η+9*g-2*(e+f))≤(ξ-16*g+e+f)) :
    Flow ρ (ξ-15*f+e) (η+7*f-2*e) (ξ-16*g+e+f) (η+9*g-2*(e+f)) (g-f) := by
  have :=h.ord
  have :=h.t3;have :=h.p3
  unfold level17 at *
  unfold trimmed at t
  simp only [Rat.min_def] at t
  apply emit (p:=8) (q:=17) (by constructor <;> decide) (by decide)
  · grind
  · exact s
  · grind
  · grind
  · unfold left;grind
  · unfold left;grind

theorem part4 (h : Plan ρ ξ η i j l o) (t : trimmed κ i j l e f g)
    (b : 0≤κ) (c : κ≤o) (s : (η+11*κ-2*(e+f+g))≤(ξ-17*κ+e+f+g)) :
    Flow ρ (ξ-16*g+e+f) (η+9*g-2*(e+f)) (ξ-17*κ+e+f+g) (η+11*κ-2*(e+f+g)) (κ-g) := by
  have :=h.ord
  have :=h.t4;have :=h.p4
  unfold level18 at *
  unfold trimmed at t
  simp only [Rat.min_def] at t
  apply emit (p:=7) (q:=18) (by constructor <;> decide) (by decide)
  · grind
  · exact s
  · grind
  · grind
  · unfold left;grind
  · unfold left;grind

theorem construct (h : Plan ρ ξ η i j l o) (s : β≤α) (t : trimmed κ i j l e f g)
    (b : limits ξ η α β κ i j l o) : Flow ρ ξ η α β κ := by
  obtain ⟨k0,k1,c,d⟩:=b
  have y:=t
  unfold trimmed at y
  unfold used at c d
  rw [←y.1,←y.2.1,←y.2.2] at c d
  have k2 : 0≤e ∧ e≤f ∧ f≤g ∧ g≤κ := by
    have :=h.ord;simp only [Rat.min_def] at y;grind
  have a1:=part1 h t k0 k1 (by grind)
  have a2:=part2 h t k0 k1 (by grind)
  have a3:=part3 h t k0 k1 (by grind)
  have a4:=part4 h t k0 k1 (by grind)
  have a5 : Flow ρ (ξ-17*κ+e+f+g) (η+11*κ-2*(e+f+g)) α β 0 := .free (by grind) (by grind) s
  exact flowCast (.join a1 (.join a2 (.join a3 (.join a4 a5)))) (by grind)

theorem formula (r0 : 0<ρ) (u : 6*ρ≤α) (v : β≤ρ) (h : Plan ρ ξ η i j l o) :
    Flow ρ ξ η α β κ ↔ limits ξ η α β κ i j l o :=
  ⟨fun s => necessary s r0 u v h,
    fun b => construct h (by grind) (e:=min κ i) (f:=min κ j) (g:=min κ l) ⟨rfl,rfl,rfl⟩ b⟩
end E612.Sea
