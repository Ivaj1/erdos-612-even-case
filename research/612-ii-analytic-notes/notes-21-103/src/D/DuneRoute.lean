import DuneSplit
namespace E612.Dune
open Hill Bank Bridge Lake Lagoon Sea
set_option maxHeartbeats 9600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

theorem journey (s : Stage r A B C D p q w k N) (g0 : 2*A≤15*r) :
    Walk r A B C D k := by
  have t:=Lake.first s
  have e :=Rat.intCast_le_intCast.mpr (by omega : D≤C)
  by_cases a : k=0
  · have :=Lake.order s
    have :=Rat.intCast_le_intCast.mpr (by omega : C≤A)
    have :=Rat.intCast_le_intCast.mpr (by omega : B≤D)
    subst k
    rw [Rat.intCast_zero]
    apply Walk.drift (by grind) (by grind) e
    rw [exactW,exactW];exact Rat.intCast_le_intCast.mpr (zeroNet s g0)
  obtain ⟨τ,i,j,h,e1,e2,e3⟩:=fractionBound s (by omega)
  obtain ⟨y,z,R,u,_⟩:=s.step
  have g : Kind p q w:=⟨by omega,by omega,by omega,by omega⟩
  let ξ:=(A:Rat)-((q:Rat)-w)*τ
  let η:=(B:Rat)+((q:Rat)-p)*τ
  have x : (C:Rat)≤ξ := by unfold ξ;grind
  have l : η≤D := by unfold η;grind
  have ff:=sub u.toStep s.start g0 g i j (ξ:=ξ) (η:=η) rfl rfl (by grind)
  have f:=costW s g0 rfl (by omega) h
  exact castWalk (.join (.move ff) (.drift x l e f)) (by unfold weight;grind)

theorem path {o : Nat} (s : Descent r A B C D k N o) (g0 : 2*A≤15*r) :
    Walk r A B C D k := by
  induction s with
  | stop a =>
    rw [Rat.intCast_zero]
    exact hold _ (Rat.intCast_le_intCast.mpr a)
  | move a b ih =>
    have :=Lake.order a;have :=a.debit
    exact castWalk (.join (journey a g0) (ih (by omega))) (by grind)

theorem lastMove (s : Step r L x y z R p q w) (g : p+q+w≤26) (dx : L≤x) (dz : R≤z) :
    ∃ ξ, Walk r x L ξ ξ (weight p q w*slice (x-L) (z-R)) := by
  have t:=lowTotal s (by omega)
  have f : Kind p q w:=⟨s.hp,s.hw,by omega,g⟩
  have :=s.left;have :=s.right;have :=f.facts
  let τ:=slice (x-L) (z-R)
  obtain ⟨i,j,h⟩:=sliceData (by omega : 0≤x-L) (by omega : 0≤z-R) (by omega)
  let ξ:=(x:Rat)-((q:Rat)-w)*τ
  have a : (((x-L:Int):Rat)+(z-R))=((q:Rat)-w)+((q:Rat)-p) := by
    have :=congrArg (fun z : Int => (z:Rat)) (by omega : x-L+(z-R)=q-w+(q-p))
    grind
  have b : ξ=(L:Rat)+((q:Rat)-p)*τ := by
    have :=congrArg (fun u => u*τ) a
    unfold ξ τ at *;grind
  exact ⟨ξ,.move (sub s dx (Bank.size s g).2.2.1 f i j rfl b (by grind))⟩

def absent (r A B : Int) (κ : Rat) : Prop := ∀ ξ η, ¬Walk r A B ξ η κ

theorem sufficient (g0 : 2*A≤15*r) (d : 0≤κ) (v : 2*κ≤b)
    (u : absent r A B κ) : funded r A B b := by
  have enough (i ξ η : Rat) (s : Walk r A B ξ η i) : i<κ := by
    by_cases c : κ≤i
    · obtain ⟨_,_,a,_⟩:=atTime s d c
      exact False.elim (u _ _ a)
    grind
  intro C D k N o y z R p q w s f l
  have x:=path s g0
  have a:=Rat.intCast_le_intCast.mp (span x).2.2.1
  unfold Sea.bill
  split
  · obtain ⟨_,t⟩:=lastMove f.toStep (by omega) a l
    have h:=enough _ _ _ (.join x t)
    unfold weight at h;grind
  have :=enough _ _ _ x
  have :=Rat.intCast_le_intCast.mpr (by omega : 0≤p+q+w-27)
  grind
end E612.Dune
