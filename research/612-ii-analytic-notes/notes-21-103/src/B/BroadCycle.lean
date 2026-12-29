import BroadCore
import LargeCounter
namespace E612.Large.Broad
set_option maxHeartbeats 5200000
set_option linter.unusedVariables false
variable {r τ n P p H C e x B i j m w U D q a b : Int}

theorem split (i : 1≤m) (l : m*(P-2)≤w) (t : w≤m*(P+13)) :
    P-2≤w/m ∧ w/m≤P+13 ∧
    (m-1)*(P-2)≤w-w/m ∧ w-w/m≤(m-1)*(P+13) := by
  have d := Int.emod_add_ediv_mul w m
  have a := Int.emod_nonneg w (show m≠0 by omega)
  have b := Int.emod_lt_of_pos w (show 0<m by omega)
  have f : P-2≤w/m := by
    by_cases g : w/m≤P-3
    · have := Int.mul_le_mul_of_nonneg_left g (show 0≤m by omega);grind
    omega
  have u : w/m≤P+13 := by
    by_cases g : P+14≤w/m
    · have := Int.mul_le_mul_of_nonneg_left g (show 0≤m by omega);grind
    omega
  have := Int.mul_le_mul_of_nonneg_left f (show 0≤m-1 by omega)
  refine ⟨f,u,by grind,?_⟩
  by_cases g : w/m=P+13
  · grind
  have := Int.mul_le_mul_of_nonneg_left (show w/m≤P+12 by omega) (show 0≤m-1 by omega)
  grind

theorem interior (hr : 7≤r) (s : Data r τ n P p H C e) (i : 1≤m)
    (l : m*(P-2)≤w) (t : w≤m*(P+13)) (u : w≤n*P+C) :
    Walk r τ (H+w) (H+(n*P+C)-w) H (H+(n*P+C)) ((3*p-3*τ)*m+w) := by
  have v := bounds s
  obtain ⟨a,k⟩ : ∃ a : Nat,m=(a:Int)+1 := ⟨(m-1).toNat,by omega⟩
  induction a generalizing m w with
  | zero =>
    rw [show m=1 by omega,Int.one_mul] at l
    have f := core hr s l (Int.le_refl _) u
    rw [show m=1 by omega, Int.mul_one]
    simpa using f
  | succ a ih =>
    obtain ⟨d,e,dl,du⟩ := split i l t
    have := Int.mul_nonneg (show 0≤m-1 by omega) (show 0≤P-2 by omega)
    have dz : w/m≤w := by omega
    have h := ih (m:=m-1) (w:=w-w/m) (by omega) dl du (by omega) (by omega)
    have f := (core hr s d dz u).join h
    rw [show 3*p-3*τ+w/m+((3*p-3*τ)*(m-1)+(w-w/m))=(3*p-3*τ)*m+w by grind] at f
    exact f

theorem failed (hr : 7≤r) (s : Data r τ n P p H C e) : Failure r τ := by
  have h := bounds s;have := s.seam;have := s.res;have := s.rem;have := s.rangeE
  have g := space s
  have ii := interior hr s h.1 g.1 g.2.1 (Int.le_refl _)
  rw [Int.add_sub_cancel,←Int.add_assoc,←Int.add_assoc] at ii
  have f := outerRun (m:=r-n-1) s (by omega) (by grind)
  have t := outerRun (m:=r-n) s (by omega) (by grind)
  have b := (f.join ii).join t.rev
  have := balance s
  apply close s b <;> grind

theorem negative (hr : 87≤r) (ht : 142≤τ) : Counter r τ := by
  obtain ⟨n,P,p,H,C,e,s⟩ := choose (r:=r) (by omega) ht
  exact (failed (by omega) s).counter
end E612.Large.Broad
