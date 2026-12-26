import Odd.ChamberEight
import Odd.ChamberNine
import Odd.ChamberChord
import Odd.WideFinish

/-! A uniform obstruction for the proposed partition. This puts restrictions
on price certificates. The graph statements with unrestricted prices keep
their exact equivalence, and the open kernel inventory is unchanged. -/
namespace E612.Odd.Chamber
open Port
set_option maxHeartbeats 3500000

variable {r H t d : ℕ} {P : Rate}

def domain (r t : ℕ) := (t=8 ∧ 46≤r) ∨ (t=9 ∧ 42≤r)
def sample (r t : ℕ) :=
  if t=8 then rows rays8 (r-46) else rows rays9 (r-42)

theorem obstructed (hr : domain r t) (g : Port.Good r r t P) (M : Model) :
    ¬matchesOn r t (sample r t) P M := by
  rcases hr with ⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sample,ite_eq_left rfl,Nat.add_sub_cancel_left]
    exact uniform run8 n g M
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sample,ite_eq_right (by decide),Nat.add_sub_cancel_left]
    exact uniform run9 n g M

def pull (H r t : ℕ) (P : Rate) : Rate := fun a b =>
  P (Port.translate ((H-r)*t) a) (Port.translate ((H-r)*t) b)

theorem pulls (hi : r≤H) (h : Port.Good H r t P) : Port.Good r r t (pull H r t P) := by
  rintro a b c v
  simp only [Active,Nat.sub_self,zero_mul,Nat.sub_zero] at v
  let j := (H-r)*t
  have tr : Active H r t (Port.translate j a) (Port.translate j b) (Port.translate j c) := by
    simp only [Active,Port.translate,j,Nat.add_sub_cancel]
    exact ⟨hi,by omega,by omega,by omega,v.2.2.2.2⟩
  have yes := h _ _ _ tr
  have eq : H*t = r*t+j := by unfold j;rw [← Nat.add_mul,Nat.add_sub_of_le hi]
  unfold Pays at *
  rw [eq,Nat.cast_add] at yes
  change _ ≤ _ + (↑(b.1+j) : ℝ) at yes
  rw [Nat.cast_add] at yes
  change P (Port.translate j a) (Port.translate j b) + _ ≤ P (Port.translate j b) (Port.translate j c) + _
  linarith only [yes]

def recenter (j : ℕ) (M : Model) : Model := fun k =>
  let f := M k
  ⟨f.c+f.u*j+f.v*j,f.u,f.v⟩

theorem recenters (hi : r≤H) (M : Model) :
    pull H r t (value H t M) = value r t (recenter ((H-r)*t) M) := by
  funext a b
  let j := (H-r)*t
  have eq : H*t=r*t+j := by unfold j;rw [← Nat.add_mul,Nat.add_sub_of_le hi]
  have ke : key H t (Port.translate ((H-r)*t) a) (Port.translate ((H-r)*t) b) = key r t a b := by
    simp only [key,Port.translate,eq,j,Nat.cast_add,add_sub_add_right_eq_sub]
  simp only [pull,value,ke,recenter]
  simp only [Port.translate,Nat.cast_add]
  ring

theorem no_planes (hr : domain r t) (hi : r≤H) (M : Model) :
    ¬Port.Good H r t (value H t M) := by
  intro g
  have v := pulls hi g
  rw [recenters hi] at v
  exact obstructed hr v _ (fun _ _ => rfl)

theorem scope (e : Wide.remaining r t) : domain r t := by
  unfold Wide.remaining at e
  unfold domain
  omega

theorem all_remaining (e : Wide.remaining r t) (hi : r≤H) (M : Model) :
    ¬Port.Good H r t (value H t M) := no_planes (scope e) hi M

/-- The prices need only fail to match the reflected transfers on the finite sample.
The exact graph condition includes equality of the minimum degree to d. -/
theorem graph_iff (hr : domain r t) (hd : d=t*(3*r-1)) (hi : r≤H) :
    Eventual r d ↔ ∃ P, Port.Good H r t P ∧
      ∀ M, ¬matchesOn r t (sample r t) (pull H r t P) M := by
  have a : 2≤r := by unfold domain at hr;omega
  have b : 0<t := by unfold domain at hr;omega
  rw [eventual_iff a,Jump.price_iff_all a b hd hi]
  exact ⟨fun ⟨P,h⟩ => ⟨P,h,obstructed hr (pulls hi h)⟩,fun ⟨P,h,_⟩ => ⟨P,h⟩⟩

/-- The restriction also applies to a general regional proof, including
any rank correction. It is the resulting price on which the test acts. -/
theorem must_split {L : ℕ} {M : Jump.Model} {g : ℕ → ℝ}
    (low : 2≤L) (ok : Radial.Regions M g L H t) (l : L≤r) (u : r≤H) (hr : domain r t)
    (N : Model) :
    ¬matchesOn r t (sample r t) (pull H r t (Radial.value H t M g r)) N :=
  obstructed hr (pulls u ((Radial.regions_iff low).mp ok r l u)) N

/-- Even an affirmative rank already settled by the kernel needs extra information. -/
theorem positive_control :
    (∃ P, Port.Good 193 193 9 P) ∧ (∀ M, ¬Port.Good 193 193 9 (value 193 9 M)) := by
  have a := (Wide.through207 (r:=193) (t:=9) (d:=9*(3*193-1))
    (by decide) (by decide) (by decide) rfl).mpr le_rfl
  exact ⟨(Jump.price_iff_all (by decide) (by decide) rfl le_rfl).mp
    ((eventual_iff (by decide)).mp a), no_planes (.inr ⟨rfl,by decide⟩) le_rfl⟩

end E612.Odd.Chamber
