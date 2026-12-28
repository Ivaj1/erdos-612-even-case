import Memory
import PeriodBound
/-! Joint necessary conditions from the unmodified word and period. -/
namespace E612.Excursion
open HalfCore Discharge
set_option maxHeartbeats 2000000
variable {r : Int} {a u : Seq} {n : Nat}

theorem necessary (s : Ledger.Word r a u) (pa : per n a) (pu : per n u)
    (bad : total a 0 n<9*r*n) :
    (29*r+67≤8*(n:Int) ∧ 297*r-157≤80*(n:Int)) ∧
    (∃ i t, t≤n ∧ small r a i ∧ small r a (i+t) ∧ G r a i t<0 ∧
      84*r+305<52*(t:Int) ∧ 47502*r-292942<27040*(t:Int) ∧
      ∀ m, i<m → m<i+t → ¬small r a m) ∧
    ∃ (M : Int) (g : Seq), 0<M ∧ (∀ j, u (j+1)*g j=M*bal r a u (j+1)) ∧
      2*M*(3*r-1)+total (keep (shift u) (shift (bal r a u)) g) 0 n
      ≤2*M*total (charge r a u) 0 n := by
  have f := period s pa pu bad
  refine ⟨f,escape s pa pu bad,?_⟩
  have := s.hr
  have hn : 0<n := by omega
  have hu (i : Nat) : 0<u i := by
    have l := s.hu (i+n-1)
    rw [show i+n-1+1=i+n by omega,pu] at l
    omega
  have cc : Checks r a u := by
    intro i
    obtain ⟨m,⟨_,v,w⟩,l⟩ := s.contacts i
    exact ⟨m,v,w,l⟩
  obtain ⟨M,g,h,q,_,_,w⟩ := external (r:=r) (t:=9) (d:=27*r-9)
    (by omega) (by omega) hn pa pu hu s.triple cc
  have t := Int.mul_nonneg (Int.mul_nonneg (show 0≤2*M by omega) (show 0≤3*r-1 by omega))
    (show 0≤9*r*n-total a 0 n-1 by omega)
  refine ⟨M,g,h,q,?_⟩
  grind
end E612.Excursion
