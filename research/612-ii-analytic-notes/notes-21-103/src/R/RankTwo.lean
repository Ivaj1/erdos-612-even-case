import External
namespace E612.Double
open HalfCore
set_option maxHeartbeats 3300000
variable {r L x y z R p q w m d t : Int} {a u : HalfCore.Seq} {n : Nat}

theorem side (h : 0<p) (v : p≤q) (f : (r-1)*p<x) (b : x≤m*p)
    (e : x+(y-(2*r-m)*q)≤m*p) : x-r*p+(y-r*q)≤0 := by
  have l : r≤m := by
    by_cases k : m≤r-1
    · have := Int.mul_le_mul_of_nonneg_right k (show 0≤p by omega);omega
    omega
  have := Int.mul_nonneg (show 0≤m-r by omega) (show 0≤q-p by omega)
  grind

theorem noCharge (s : Scalar 2 d n a u) (ha : ∀ i, 1≤a i)
    (cc : Checks 2 a u) (j : Nat) : charge 2 a u (j+1)≤0 := by
  have b := s.triple j; have c := s.triple (j+1); have e := s.triple (j+2)
  obtain ⟨m,_,mx,_,left⟩ := cc j
  obtain ⟨k,_,mz,_,right⟩ := cc (j+2)
  have := ha j;have := ha (j+4)
  have hp := s.hu (j+1); have hw := s.hu (j+3)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c e mz right
  unfold charge
  split
  next h =>
    simp only [Nat.add_assoc,Nat.reduceAdd] at h
    have h1 := side (r:=2) (x:=a (j+1)) (y:=a (j+2)) (q:=u (j+2)) hp
      (by omega) (by omega) mx (by omega)
    have h2 := side (r:=2) (x:=a (j+3)) (y:=a (j+2)) (q:=u (j+2)) hw
      (by omega) (by omega) mz (by omega)
    simp only [bal,Nat.add_assoc,Nat.reduceAdd]
    omega
  omega

theorem two (s : Scalar 2 (t*(3*2-1)) n a u)
    (ha : ∀ i, 1≤a i) (cc : Checks 2 a u) : 2*t*n≤total a 0 n := by
  obtain ⟨M,g,hm,_,nn,_,h⟩ := Discharge.external (t:=t) s.hr rfl s.pos s.pa s.pu s.hu s.triple cc
  have aux (i k : Nat) : total (charge 2 a u) (i+1) k≤0 := by
    induction k generalizing i with
    | zero => simp [total]
    | succ k ih => rw [total];have := noCharge s ha cc i;have := ih (i+1);omega
  have cmp : per n (charge 2 a u) := by
    intro i;simp only [charge,bal,Discharge.move s.pa,Discharge.move s.pu,s.pa i,s.pu i]
  have hh := aux 0 n
  rw [around cmp] at hh
  have nt {v : HalfCore.Seq} (p : ∀ i, 0≤v i) (i k : Nat) : 0≤total v i k := by
    induction k generalizing i with
    | zero => simp [total]
    | succ k ih => rw [total];have := p i;have := ih (i+1);omega
  have := nt nn 0 n
  have := Int.mul_nonneg (show 0≤2*M by omega) (show 0≤ -total (charge 2 a u) 0 n by omega)
  by_cases v : 2*t*n≤total a 0 n
  · exact v
  have := s.hr
  have := Int.mul_pos (show 0<2*M by omega)
    (Int.mul_pos (show 0<3*2-1 by omega) (show 0<2*t*n-total a 0 n by omega))
  grind
end E612.Double
