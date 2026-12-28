import Memory
/-! Embed every uninterrupted interval of ordinary highs into an alternating
    chain, extending it by a selected high at either end when necessary. -/
namespace E612.Discharge
open HalfCore
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {r d M : Int} {a u b g v W : Seq} {i j k n : Nat}

def ordinary (b u : Seq) (j : Nat) := 0<b (j+3) ∧ ¬chosen b u (j+2)
noncomputable def dues (u b : Seq) (j : Nat) :=
  if ordinary b u j then 2*u (j+3) else 0
noncomputable def pot (u b : Seq) (j : Nat) :=
  if free b u j then 2*u (j+2)-1 else 0
abbrev byTwo (F : Seq) (j : Nat) (i : Nat) := F (j+2*i)

theorem subpath (s : Account r d M a u b g v W) (pos : 0<k)
    (h : ∀ i, i<k → ordinary b u (j+2*i)) :
    ∃ i l m : Nat, l+k≤m ∧
      Exact r d (oddAt u i) (evenAt u i) (oddAt a i) (evenAt a i) m ∧
      (∀ z, z<k → req (oddAt u i) (evenAt u i) (l+z)=dues u b (j+2*z)) ∧
      (∀ z, z≤k → avail m (oddAt u i) (evenAt u i) (l+z)=pot u b (j+2*z)) := by
  let l : Nat := if chosen b u j then 1 else 0
  let t : Nat := if chosen b u (j+2*k+2) then 1 else 0
  let i := j+2-2*l
  let m := l+k+t
  have ll : (l=1 ∧ chosen b u j) ∨ (l=0 ∧ ¬chosen b u j) := by unfold l; split <;> grind
  have tt : (t=1 ∧ chosen b u (j+2*k+2)) ∨ (t=0 ∧ ¬chosen b u (j+2*k+2)) := by
    unfold t; split <;> grind
  have id : i+2*l=j+2 := by unfold i; omega
  have ml : l+k≤m := by unfold m; omega
  have high (x) (hx : x<m) : 0<b (i+2*x+1) := by
    by_cases le : x<l
    · rw [show i+2*x+1=j+1 by omega]
      exact (ll.resolve_right (by omega)).2.1
    by_cases ge : l+k≤x
    · have mt : m=l+k+t := rfl
      rw [show i+2*x+1=j+2*k+2+1 by omega]
      exact (tt.resolve_right (by omega)).2.1
    rw [show i+2*x+1=j+2*(x-l)+3 by omega]
    exact (h (x-l) (by omega)).1
  have low (x) (hx : x≤m) : b (i+2*x)<0 := by
    by_cases z : x<m
    · exact (adjacent s.toLine _).2 (high x z)
    have hi := (adjacent s.toLine (i+2*(x-1)+1)).1 (high (x-1) (by omega))
    rw [show i+2*(x-1)+1+1=i+2*x by omega] at hi
    exact hi
  have conv (y) (hy : y<m) : peak (oddAt u i) (evenAt u i) y ↔ chosen b u (i+2*y) := by
    unfold peak chosen oddAt evenAt
    rw [show i+2*(y+1)=i+2*y+2 by omega]
    have := high y hy
    exact ⟨fun f=>⟨this,f⟩,fun f=>f.2⟩
  refine ⟨i,l,m,ml,path s low high,?_,?_⟩
  · intro z hz
    have e := h z hz
    have g : ¬peak (oddAt u i) (evenAt u i) (l+z) := by
      rw [conv _ (by omega),show i+2*(l+z)=j+2*z+2 by omega]
      exact e.2
    unfold dues req
    rw [ite_eq_left e,ite_eq_right g]
    unfold oddAt
    rw [show i+2*(l+z)+1=j+2*z+3 by omega]
  intro z hz
  have iz : i+2*(l+z)=j+2*z+2 := by omega
  have lo : b (j+2*z+2)<0 := by rw [←iz]; exact low _ (by omega)
  have iff : taken m (oddAt u i) (evenAt u i) (l+z) ↔ ¬free b u (j+2*z) := by
    constructor
    · rintro (⟨e,x⟩|⟨e,x⟩)
      · rw [conv _ (by omega),show i+2*(l+z-1)=j+2*z by omega] at x
        exact fun f => f.2.1 x
      rw [conv _ e,iz] at x
      exact fun f => f.2.2 x
    intro h'
    by_cases e : chosen b u (j+2*z)
    · have lh : 0<l+z := by
        by_cases g : z=0
        · subst z; simp only [Nat.mul_zero,Nat.add_zero] at e
          have := (ll.resolve_right (fun v => v.2 e)).1
          omega
        omega
      exact .inl ⟨lh,(conv _ (by omega)).mpr (by rw [show i+2*(l+z-1)=j+2*z by omega]; exact e)⟩
    have y : chosen b u (j+2*z+2) := by
      by_cases n : chosen b u (j+2*z+2)
      · exact n
      exact False.elim (h' ⟨lo,e,n⟩)
    have m' : l+z<m := by
      by_cases g : z=k
      · subst z
        have := (tt.resolve_right (fun v => v.2 y)).1
        unfold m; omega
      omega
    exact .inr ⟨m',(conv _ m').mpr (by rw [iz]; exact y)⟩
  unfold avail pot
  by_cases e : free b u (j+2*z)
  · rw [ite_eq_left e, ite_eq_right (fun v => iff.mp v e)]
    unfold evenAt; rw [iz]
  rw [ite_eq_right e, ite_eq_left (iff.mpr e)]
end E612.Discharge
