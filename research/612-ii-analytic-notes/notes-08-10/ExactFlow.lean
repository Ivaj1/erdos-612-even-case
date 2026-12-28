import Oriented
/-! From contacts of the original word to exact, oriented reserves. -/
namespace E612.Discharge
open HalfCore
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {r d M : Int} {a u b g v W : Seq} {i j k n : Nat}

theorem zeroAccount (s : Line r d M a u b g v) (cc : Checks r a u) :
    Account r d M a u b g v (fun _ => 0) := by
  refine ⟨s,cc,fun _ _ =>rfl,fun _ _ =>⟨rfl,rfl⟩,?_⟩
  intro j hj e l h lp hp lm hm c
  have f := s.pair (j-1); rw [show j-1+1=j by omega] at f
  have := s.pair j
  have := sign s j
  have := s.prod j
  have := Int.mul_nonneg lp (show 0≤ -g (j-1)-g j by omega)
  have := Int.mul_nonneg hp (show 0≤ -g (j+1)-g j by omega)
  have := Int.mul_nonneg (show 0≤2*u j-l-h by omega) (show 0≤ -g j by omega)
  grind

theorem fluxPer (up : per n u) (bp : per n b) (gp : per n g) (M : Int) :
    flux M u b g n=flux M u b g 0 := by
  have bu (i : Nat) : u (n+i)=u i := by rw [Nat.add_comm,up]
  have bb (i : Nat) : b (n+i)=b i := by rw [Nat.add_comm,bp]
  have bg (i : Nat) : g (n+i)=g i := by rw [Nat.add_comm,gp]
  simp only [flux,gross,lower,upper,flow,excess,dues,pot,ordinary,free,chosen,
    Nat.add_assoc,Nat.reduceAdd,Nat.zero_add,bu,bb,bg,
    show u n=u 0 by simpa using up 0]

theorem exactCircle (s : Line r d M a u b g v) (cc : Checks r a u)
    (up : per n u) (bp : per n b) (vp : per n v) :
    2*M*total v 0 n + total (oriented M u b g) 0 n=0 := by
  have w := fluxInterval (zeroAccount s cc) 0 n
  rw [around vp,Nat.zero_add,fluxPer up bp (periodRatio s up bp)] at w
  omega

theorem physicalAccount {t : Int} (hr : 2≤r)
    (hd : d=t*(3*r-1)) (pos : 0<n)
    (pa : per n a) (pu : per n u) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1))
    (cc : Checks r a u) :
    ∃ (M : Int) (g : Seq), 0<M ∧ (∀ j, u (j+1)*g j=M*bal r a u (j+1)) ∧
      (∀ j, keep (shift u) (shift (bal r a u)) g (j+4)≤
        oriented M (shift u) (shift (bal r a u)) g j) ∧
      2*M*((3*r-1)*(r*t*n-total a 0 n)) +
        total (oriented M (shift u) (shift (bal r a u)) g) 0 n
        = 2*M*total (charge r a u) 0 n := by
  have s := fromChecks hr pos pa pu hu tr cc
  obtain ⟨M,g,h⟩ := toLine s
  refine ⟨M,g,h.hm,h.prod,retained (zeroAccount h (fun j=>cc (j+1))),?_⟩
  have bp : per n (bal r a u) := by intro i; unfold bal; rw [pa,pu]
  have w := exactCircle (n:=n) h (fun j=>cc (j+1))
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
