import OpenNine
/-!
Bridge from all centered contacts on a positive periodic word.
The cyclic theorem below imports only Std and the independent local modules.
-/
namespace E612.Alternating
set_option maxHeartbeats 1900000
set_option linter.unusedVariables false
variable {r d t p q x y m : Int} {a u : Seq} {n : Nat}

theorem pairSmall (hp : 0<p) (ord : p≤q) (size : x≤m*p)
    (joint : x+y-(2*r-m)*q≤m*p) : x*q+y*p≤2*r*p*q := by
  have := Int.mul_nonneg (show 0≤q-p by omega) (show 0≤m*p-x by omega)
  have := Int.mul_nonneg (show 0≤p by omega) (show 0≤m*p-(x+y-(2*r-m)*q) by omega)
  grind

theorem fromChecks (hr : 2≤r) (hd : d≤2*r*r+3*r) (pos : 0<n)
    (pa : per n a) (pu : per n u) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1))
    (cc : Checks r a u) : Scalar r d n a u := by
  refine ⟨hr,hd,pos,pa,pu,hu,tr,?_⟩
  intro i
  obtain ⟨j,_,size,_,s⟩ := cc (i+n-1)
  rw [show i+n-1+1=i+n by omega,pa i,pu i] at size
  rw [show i+n-1+1=i+n by omega,show i+n-1+2=i+1+n by omega,pa i,pu i,pa (i+1),pu (i+1)] at s
  obtain ⟨k,_,size',_,s'⟩ := cc i
  by_cases o : u i ≤ u (i+1)
  · exact pairSmall (hu i) o size (by omega)
  have w := pairSmall (r:=r) (y:=a i) (hu (i+1)) (show u (i+1)≤u i by omega) size'
    (by omega)
  grind

theorem signedContacts (hr : 2≤r) (hd : d≤2*r*r+3*r)
    (degree : d=t*(3*r-1)) (pos : 0<n)
    (pa : per n a) (pu : per n u) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1))
    (cc : Checks r a u) :
    (3*r-1)*(r*t*n-total a 0 n) ≤ total (charge r a u) 0 n :=
  compression (fromChecks hr hd pos pa pu hu tr cc) degree

theorem nine (hr : 16≤r) (pos : 0<n)
    (pa : per n a) (pu : per n u) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=27*r-9+u (i+1))
    (cc : Checks r a u)
    (pay : total (charge r a u) 0 n≤0) :
    r*9*n ≤ total a 0 n := by
  have hd : 27*r-9≤2*r*r+3*r := by
    have := multipliers (t:=9) (r:=r) (by omega) (by decide) (by omega)
    omega
  have h := signedContacts (r:=r) (t:=9) (by omega) hd (by omega) pos pa pu hu tr cc
  by_cases b : total a 0 n < r*9*n
  · have := Int.mul_pos (show 0<3*r-1 by omega) (show 0<r*9*n-total a 0 n by omega)
    omega
  omega

-- No ancillary Line or ratio choices in this corollary.
theorem stripGap (hr : 16≤r) (pos : 0<n)
    (pa : per n a) (pu : per n u) (hu : ∀ i, 0<u i) (ha : ∀ i, 1≤a i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=27*r-9+u (i+1))
    (cc : Checks r a u)
    (i m : Nat) (ix : 1≤i) (hm : 1≤m)
    (ok : ∀ j, i<j → j<i+m → charge r a u j≤0)
    (L : 0<bal r a u (i+1) → a i+a (i+1)≤14*r+17)
    (R : 0<bal r a u (i+m+1) → a (i+m+1)+a (i+m+2)≤14*r+17) :
    total (bal r a u) (i+1) (m+1)≤0 := by
  have hd : 27*r-9≤2*r*r+3*r := by
    have := multipliers (t:=9) (r:=r) (by omega) (by decide) (by omega)
    omega
  obtain ⟨M,g,s⟩ := toLine (fromChecks (by omega : 2≤r) hd pos pa pu hu tr cc)
  have cc' : Checks r (fun j => a (j+1)) (fun j => u (j+1)) := fun j => cc (j+1)
  have w := twoCuts s hr (fun j => ha (j+1)) cc' ix hm
    (by intro j u v; have := ok j u v; omega)
    (by simp only [show i-1+1=i by omega]; exact L) R
  have sh (j k : Nat) : total (fun l => bal r a u (l+1)) j k=total (bal r a u) (j+1) k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => rw [total,total,ih]
  rw [sh] at w
  exact w
end E612.Alternating

