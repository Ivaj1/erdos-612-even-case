import SeaWindow
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

def used (κ i j l : Rat) := min κ i + min κ j + min κ l
def limits (ξ η α β κ i j l o : Rat) :=
  0≤κ ∧ κ≤o ∧ 17*κ-used κ i j l≤ξ-α ∧
  93*κ-19*used κ i j l≤10*(β-η)-(ξ-α)

structure Plan (ρ ξ η i j l o : Rat) : Prop where
  ord : 0≤i ∧ i≤j ∧ j≤l ∧ l≤o
  start : 0≤level15 ρ ξ η ∧ 0≤level16 ρ ξ η ∧ 0≤level17 ρ ξ η ∧ 0≤level18 ρ ξ η
  t1 : 84*i=level15 ρ ξ η
  t2 : 120*j=level16 ρ ξ η+31*i
  t3 : 160*l=level17 ρ ξ η+33*(i+j)
  t4 : 204*o=level18 ρ ξ η+35*(i+j+l)
  p1 : 5*ξ≤10*(3*ρ+η)
  p2 : 7*(ξ-14*i)≤9*(5*ρ+η+5*i)
  p3 : 9*(ξ-15*j+i)≤8*(7*ρ+η+7*j-2*i)
  p4 : 11*(ξ-16*l+i+j)≤7*(9*ρ+η+9*l-2*(i+j))

theorem caps {a b c d : Rat} (s : Times ρ ξ η α β κ a b c d)
    (h : Plan ρ ξ η i j l o) : a≤i ∧ a+b≤j ∧ a+b+c≤l ∧ κ≤o := by
  have t:=h.start
  have :=s.at15.2.1;have :=s.at16.2.1;have :=s.at17.2.1;have :=s.at18.2.1
  have :=h.t1;have :=h.t2;have :=h.t3;have :=h.t4;have :=s.sum
  simp only [Rat.max_def] at *
  grind

theorem necessary (s : Flow ρ ξ η α β κ) (r0 : 0<ρ) (u : 6*ρ≤α) (v : β≤ρ)
    (h : Plan ρ ξ η i j l o) : limits ξ η α β κ i j l o := by
  obtain ⟨a,b,c,d,z⟩:=count s r0 u v
  have :=caps z h;have :=z.pos;have :=z.sum;have :=z.horiz;have :=z.vert
  unfold limits used
  simp only [Rat.min_def];grind

theorem emit (h : Kind p q 1) (v : p+q=25)
    (t : 0≤τ) (d : β≤α) (a : ξ-α=((q:Rat)-1)*τ) (b : β-η=((q:Rat)-p)*τ)
    (g : 0<τ → left ρ ξ η p q) (e : 0<τ → left ρ β α 1 q) :
    Flow ρ ξ η α β τ := by
  by_cases j : τ=0
  · rw [j];exact .free (by grind) (by grind) d
  have f : 0<τ := by grind
  have z : Arc ρ ξ η α β τ p q 1 := ⟨h,t,g f,e f,by grind,b,d⟩
  have l : 27-(p:Rat)-q-1=1 := by have :=congrArg (fun u : Int => (u:Rat)) v;grind
  exact flowCast (.take z) (by grind)
end E612.Sea
