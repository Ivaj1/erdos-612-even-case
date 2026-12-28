import Tariff
/-! A cyclic inequality with an explicit, bounded-radius exterior credit.
The centers of charge and keep differ by a cyclic shift of two. -/
namespace E612.Discharge
open HalfCore
set_option maxHeartbeats 2200000
set_option linter.unusedVariables false
variable {r d t M : Int} {a b u g v : Seq} {n : Nat}

theorem move (p : per n a) (i j : Nat) : a (i+n+j)=a (i+j) := by
  rw [show i+n+j=i+j+n by omega,p]

theorem periodKeep (up : per n u) (bp : per n b) (gp : per n g) : per n (keep u b g) := by
  intro j
  have f : free b u (j+n) ↔ free b u j := by
    simp only [free,chosen,move up,move bp,up j,show j+n+2+1=j+n+3 by omega,show j+n+2+2=j+n+4 by omega]
  unfold keep
  by_cases e : free b u j
  · rw [ite_eq_left (f.mpr e),ite_eq_left e,move up,move gp,move up,move up,move gp,move gp]
  rw [ite_eq_right (fun v => e (f.mp v)),ite_eq_right e]

theorem periodRatio (s : Line r d M a u b g v)
    (up : per n u) (bp : per n b) : per n g := by
  intro j
  have k := s.prod (j+n)
  rw [up j,bp j,← s.prod j] at k
  exact Int.eq_of_mul_eq_mul_left (show u j≠0 by have := s.hu j; omega) k

theorem general (s : Line r d M a u b g v) (cc : Checks r a u)

    (up : per n u) (bp : per n b) (vp : per n v) :
    2*M*total v 0 n + total (keep u b g) 0 n ≤ 0 := by
  have k := periodKeep up bp (periodRatio s up bp)
  have e := cyclePaid (n:=n) (accounts s cc)
    (by intro i; unfold rebate advance; rw [move vp,k]) (fun j => move bp j 2)
  have tr (i h : Nat) : total (advance v) i h=total v (i+2) h := by
    induction h generalizing i with
    | zero => rfl
    | succ h ih => rw [total,total,ih]; rfl
  rw [tr,around vp] at e
  exact e

def shift (f : Seq) (i : Nat) := f (i+1)

theorem external (hr : 2≤r)
    (hd : d=t*(3*r-1)) (pos : 0<n)
    (pa : per n a) (pu : per n u) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1))
    (cc : Checks r a u) :
    ∃ (M : Int) (g : Seq), 0<M ∧ (∀ j, u (j+1)*g j=M*bal r a u (j+1)) ∧
      (∀ j, 0≤keep (shift u) (shift (bal r a u)) g j) ∧
      (∀ j, free (shift (bal r a u)) (shift u) j →
        -g (j+2)≤keep (shift u) (shift (bal r a u)) g j) ∧
      2*M*((3*r-1)*(r*t*n-total a 0 n)) + total (keep (shift u) (shift (bal r a u)) g) 0 n
        ≤ 2*M*total (charge r a u) 0 n := by
  have s := fromChecks hr pos pa pu hu tr cc
  obtain ⟨M,g,h⟩ := toLine s
  refine ⟨M,g,h.hm,h.prod,nonnegative h,retain h,?_⟩
  have bp : per n (bal r a u) := by intro i; unfold bal; rw [pa,pu]
  have w := general (n:=n) h (fun j=>cc (j+1))
    (fun j=>move pu j 1) (fun j=>move bp j 1)
    (by intro i; simp only [charge,bal,move pa,move pu,pa i,pu i])
  have aux (i j : Nat) : total (fun l => bal r a u (l+1)-charge r a u l) i j =
      total (bal r a u) (i+1) j-total (charge r a u) i j := by
    induction j generalizing i with
    | zero => simp [total]
    | succ j ih => rw [total,total,total,ih]; omega
  rw [aux,around bp,calcTotal s hd,Int.mul_sub] at w
  unfold shift
  omega
end E612.Discharge
