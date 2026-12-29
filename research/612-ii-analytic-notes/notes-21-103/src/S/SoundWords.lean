import SoundBasis
namespace E612.Sound
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem shadow (s : Stage r A B C D p q w k N) :
    Track r (W A B) (diff A B) (W C D) (diff C D) k := by
  have t:=Lake.first s
  have e : 0≤diff C D := by
    have :=Rat.intCast_le_intCast.mpr (by omega : D≤C)
    unfold diff;grind
  by_cases a : k=0
  · have :=Lake.order s
    rw [a, Rat.intCast_zero]
    have :=Rat.intCast_le_intCast.mpr (by omega : C-D≤A-B)
    have :=Rat.intCast_le_intCast.mpr (by omega : A-C≤10*(D-B))
    exact .rest (by unfold W;grind) (by unfold diff;grind) e
  obtain ⟨τ,i,j,h,e1,e2,e3⟩:=fractionBound s (by omega)
  obtain ⟨y,z,R,u,_⟩:=s.step
  have g : Kind p q w:=⟨by omega,by omega,by omega,by omega⟩
  let ξ:=W A B+drift p q w*τ
  let η:=diff A B-slope p q w*τ
  have a0 : ξ≤W C D := by unfold ξ W drift;grind
  have b0 : diff C D≤η := by unfold η diff slope;grind
  have ff:=piece u.toStep g i j (α:=ξ) (β:=η) rfl rfl (by grind)
  exact castTrack (.join (.pay ff) (.rest a0 b0 e)) (by unfold price;grind)

theorem whole {o : Nat} (s : Descent r A B C D k N o) :
    Track r (W A B) (diff A B) (W C D) (diff C D) k := by
  induction s with
  | stop a =>
    have :=Rat.intCast_le_intCast.mpr a
    rw [Rat.intCast_zero]
    exact .rest (by grind) (by grind) (by unfold diff;grind)
  | move a b ih =>
    exact castTrack (.join (shadow a) ih) (by grind)

theorem last (s : Step r L x y z R p q w) (g : p+q+w≤26) (dx : L≤x) (dz : R≤z) :
    ∃ ξ, Track r (W x L) (diff x L) ξ 0
      ((27-(p:Rat)-q-w)*slice (x-L) (z-R)) := by
  have t:=lowTotal s (by omega)
  have f : Kind p q w:=⟨s.hp,s.hw,by omega,g⟩
  have :=s.left;have :=s.right;have :=f.facts
  let τ:=slice (x-L) (z-R)
  obtain ⟨i,j,h⟩:=sliceData (by omega : 0≤x-L) (by omega : 0≤z-R) (by omega)
  have b : 0=diff x L-slope p q w*τ := by
    have :=congrArg (fun z : Int => (z:Rat)) (by omega : x-L+(z-R)=2*q-p-w)
    have :=congrArg (fun u => u*τ) this
    unfold diff slope τ at *;grind
  exact ⟨_,.pay (piece s f i j rfl b (by grind))⟩

theorem reach {o : Nat} (t : Descent r A B C D k N o) (s : Window r D C y z R p q w)
    (u : R≤z) (l : ((b-2*k:Int):Rat)<Sea.bill (C-D) (z-R) (p+q+w-27)) :
    ∃ ξ κ, Track r (W A B) (diff A B) ξ 0 κ ∧ (b:Rat)<2*κ := by
  have j:=whole t
  have a:=(Bank.ends (Lake.forget (Lake.descent t).1)).2.1
  unfold Sea.bill at l
  split at l
  · obtain ⟨ξ,ff⟩:=last s.toStep (by omega) a u
    exact ⟨ξ,_,.join j ff,by grind⟩
  have :=Rat.intCast_le_intCast.mpr (by omega : 0≤p+q+w-27)
  have :=span j
  exact ⟨W C D,_,.join j (.rest (by grind) (by grind) (by grind)),by grind⟩
end E612.Sound
