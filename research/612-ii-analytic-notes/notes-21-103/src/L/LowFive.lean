import External
namespace E612.SmallFive
open HalfCore
set_option maxHeartbeats 3000000
variable {r L x y z R p q w : Int} {a u : HalfCore.Seq} {n : Nat}

theorem base (hr : 2≤r) (ru : r≤2)
    (hx : 1≤x) (hz : 1≤z) (hp : 1≤p) (hw : 1≤w) (b : p+w≤q) (hy : r*q<y)
    (tr : x+y+z=5*(3*r-1)+q) (l : q+1≤z+p) (e : q+1≤x+w)
    (f : x*q+y*p≤2*r*p*q) (g : y*w+z*q≤2*r*q*w) :
    x-r*p+(y-r*q)+(z-r*w)≤0 := by
  have hq : 1≤q := by omega
  have h : 0≤2*r*q-y := by
    by_cases t : 2*r*q<y
    · have := Int.mul_pos hp (show 0<y-2*r*q by omega)
      have := Int.mul_pos hx hq;grind
    omega
  have t : x+z≤2*r*q-y := by
    by_cases d : 2*r*q-y<x+z
    · have := Int.mul_pos hq (show 0<x+z-(2*r*q-y) by omega)
      have := Int.mul_nonneg (show 0≤q-p-w by omega) h;grind
    omega
  have cap (k : Int) (a : p+w≤k) : q*(x+z)≤k*(2*r*q-y) := by
    have := Int.mul_nonneg (show 0≤k-p-w by omega) h;grind
  by_cases d : x-r*p+(y-r*q)+(z-r*w)≤0
  · exact d
  have hr2 : r=2 := by omega
  subst r
  have jq : q=9 := by omega
  subst q
  have := cap 7 (by omega);omega

theorem noCharge (s : Scalar r (5*(3*r-1)) n a u) (ru : r≤2) (ha : ∀ i, 1≤a i) (j : Nat) :
    charge r a u (j+1)≤0 := by
  have k := s.triple j; have b := s.triple (j+1); have c := s.triple (j+2)
  have g := s.pair (j+1);have f := s.pair (j+2)
  have := ha j;have := ha (j+4)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c g f
  unfold charge
  split
  next h =>
    exact base (r:=r) (x:=a (j+1)) (y:=a (j+2)) (z:=a (j+3)) (p:=u (j+1)) (q:=u (j+2))
      (w:=u (j+3)) s.hr ru (ha _) (ha _) (s.hu _) (s.hu _) h.2 h.1 b (by omega) (by omega) g f
  omega

theorem lowRank (s : Scalar r (5*(3*r-1)) n a u) (ru : r≤2)
    (ha : ∀ i, 1≤a i) (cc : Checks r a u) : r*5*n≤total a 0 n := by
  obtain ⟨M,g,hm,_,nn,_,h⟩ := Discharge.external (t:=5) s.hr rfl s.pos s.pa s.pu s.hu s.triple cc
  have t (i k : Nat) : total (charge r a u) (i+1) k≤0 := by
    induction k generalizing i with
    | zero => simp [total]
    | succ k ih => rw [total];have := noCharge s ru ha i;have := ih (i+1);omega
  have cmp : per n (charge r a u) := by
    intro i;simp only [charge,bal,Discharge.move s.pa,Discharge.move s.pu,s.pa i,s.pu i]
  have hh := t 0 n
  rw [around cmp] at hh
  have nt {v : HalfCore.Seq} (p : ∀ i, 0≤v i) (i k : Nat) : 0≤total v i k := by
    induction k generalizing i with
    | zero => simp [total]
    | succ k ih => rw [total];have := p i;have := ih (i+1);omega
  have := nt nn 0 n
  have := Int.mul_nonneg (show 0≤2*M by omega) (show 0≤ -total (charge r a u) 0 n by omega)
  by_cases v : r*5*n≤total a 0 n
  · exact v
  have := s.hr
  have := Int.mul_pos (show 0<2*M by omega)
    (Int.mul_pos (show 0<3*r-1 by omega) (show 0<r*5*n-total a 0 n by omega))
  grind
end E612.SmallFive
