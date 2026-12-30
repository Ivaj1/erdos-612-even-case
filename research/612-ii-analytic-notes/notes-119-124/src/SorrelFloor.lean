import SorrelBounds
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

def floor8 (r : Int) := 14*(r*r-22*r+25)
def floor9 (r : Int) := 2*min (3*r*r-11*r+566) (9*r*r-235*r+232)
def bottom (T r : Int) := if T=8 then floor8 r else floor9 r

theorem positive (ht : T=8 ∨ T=9) (hr : 26≤r) : 0<bottom T r := by
  have :=Int.mul_nonneg (show 0≤r-26 by omega) (show 0≤r-26 by omega)
  unfold bottom floor8 floor9
  split <;> grind

theorem start8 (s : Gate 8 r L x y z R p q w) (hr : 26≤r) (d : p+q+w≤24) :
    floor8 r≤margin0 8 r x L := by
  obtain ⟨j,b⟩:=eightBounds s d hr
  have v:=Int.mul_le_mul_of_nonneg_left b (show 0≤14*(r-3)-56 by omega)
  have f : 0≤depth 8 r x L := by unfold depth;omega
  unfold floor8 margin0 W flat slope base
  rw [show max 0 (depth 8 r x L)=depth 8 r x L by omega]
  simp only [↓reduceIte]
  unfold depth;grind

theorem start9 (s : Gate 9 r L x y z R p q w) (hr : 26≤r) (d : p+q+w≤27) :
    floor9 r≤margin0 9 r x L := by
  have h:=nineBounds s d hr
  have f : 0≤depth 9 r x L := by unfold depth;omega
  unfold floor9 margin0 W flat slope base
  rw [show max 0 (depth 9 r x L)=depth 9 r x L by omega]
  simp only [show (9:Int)≠8 by decide,show r≠16 by omega,↓reduceIte]
  unfold depth
  rcases h with ⟨j,b⟩|⟨j,b⟩ <;>
    have v:=Int.mul_le_mul_of_nonneg_left b (show 0≤12*(r-3)-56 by omega) <;> grind

theorem floors (ht : T=8 ∨ T=9) (hr : 26≤r) :
    Allowed T r (fun _ _=>bottom T r) := by
  intro L x y z R p q w s h
  unfold excess threshold at h
  rw [ite_eq_right (show r≠16 by omega)] at h
  unfold bottom
  rcases ht with k|k
  · subst T;exact start8 s hr (by omega)
  subst T;exact start9 s hr (by omega)
end E612.Sorrel
