import Mixed
import Bands
/-!
An integer price obtained from minimum continuation costs.
The open-path theorems are sufficient, without a choice of origin on a cycle.
-/
namespace E612.Envelope
open Seams Mixed
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C F k : Int}

structure Allowed (r L x y z R p q w : Int) : Prop extends Step r L x y z R p q w where
  sides : p+q+w=27 → contactSides r x z p q w
  height : 27≤p+q+w ∨ 10*y≤189*r-90

inductive Trail (r : Int) : Int → Int → Int → Int → Int → Prop where
  | nil (A B : Int) : Trail r A B A B 0
  | cons {L x y z R p q w C F k : Int} (a : Allowed r L x y z R p q w)
      (t : Trail r R z C F k) : Trail r x L C F (cost r p q w + k)

theorem narrow (hr : r<119) (a : Trail r A B C F k) : Mixed.Path r A B C F k := by
  induction a with
  | nil => exact .nil _ _
  | @cons L x y z R p q w C F k s t ih =>
    refine .cons ⟨s.toStep,?_,s.sides⟩ ih
    have := s.height
    by_cases b : p+q+w<27
    · have := Bands.types s.toStep (by omega) b
      omega
    omega

theorem broad (a : Trail r A B C F k) : Bands.Path r A B C F k := by
  induction a with
  | nil => exact .nil _ _
  | cons s t ih => exact .cons s.toStep s.height ih

def due (r A B v : Int) : Prop :=
  ∃ C F k, 1≤C ∧ 1≤F ∧ lit r C F ∧ Trail r A B C F k ∧ v=12*k+reserve r F C

theorem minimum (P : Int → Prop) (b : Int) (h : ∀ v, P v → b≤v)
    (u : Int) (n : Nat) (p : P u) (s : u≤b+n) : ∃ v, P v ∧ ∀ w, P w → v≤w := by
  induction n generalizing u with
  | zero => exact ⟨u,p,fun w pw => by have := h w pw; omega⟩
  | succ n ih =>
    by_cases t : ∃ v, P v ∧ v<u
    · obtain ⟨v,f,l⟩ := t; exact ih v f (by omega)
    exact ⟨u,p,fun w pw => by
      by_cases a : w<u
      · exact False.elim (t ⟨w,pw,a⟩)
      omega⟩

theorem lower (hr : 16≤r) (a : 1≤A) (b : 1≤B) (l : lit r A B)
    (v : Int) (u : due r A B v) : -reserve r A B≤v := by
  obtain ⟨C,F,k,c,f,ll,t,u⟩ := u
  by_cases g : 119≤r
  · have := Bands.compensated g (broad t)
    have eq : Bands.slack r C F=Bands.slack r F C := by
      unfold Bands.slack room2; omega
    rw [eq] at this
    unfold Bands.slack at this
    unfold reserve at *
    omega
  have := compensation hr (narrow (by omega) t) a b c f l ll
  omega

def Good (r A B v : Int) : Prop :=
  (16≤r ∧ 1≤A ∧ 1≤B ∧ lit r A B) →
    due r A B v ∧ -reserve r A B≤v ∧ v≤reserve r B A ∧ ∀ w, due r A B w → v≤w

theorem existsGood (r A B : Int) : ∃ v, Good r A B v := by
  by_cases e : 16≤r ∧ 1≤A ∧ 1≤B ∧ lit r A B
  · obtain ⟨h,a,b,l⟩ := e
    have t : due r A B (reserve r B A) := ⟨A,B,0,a,b,l,.nil A B,by omega⟩
    obtain ⟨v,u,k⟩ := minimum _ _ (lower h a b l) _ (reserve r B A+reserve r A B).toNat t (by omega)
    exact ⟨v,fun _ => ⟨u,lower h a b l v u,k _ t,k⟩⟩
  exact ⟨0,fun u => False.elim (e u)⟩

noncomputable def value (r A B : Int) : Int := Classical.choose (existsGood r A B)
theorem good (r A B : Int) : Good r A B (value r A B) := Classical.choose_spec (existsGood r A B)

theorem transfer (s : Allowed r L x y z R p q w) :
    value r x L-value r R z≤12*cost r p q w := by
  have u := good r x L ⟨s.hr,s.hx,s.hL,s.start⟩
  obtain ⟨C,F,k,c,f,l,t,v⟩ := (good r R z ⟨s.hr,s.hR,s.hz,s.finish⟩).1
  have := u.2.2.2 _ ⟨C,F,cost r p q w+k,c,f,l,.cons s t,rfl⟩
  omega
end E612.Envelope

