import AlderSlope
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

def seam (r t : Int) (a u : Seq) (i : Nat) :=
  a i=r*t ∧ a (i+1)=r*t ∧ u i=t ∧ u (i+1)=t

theorem four (s : Grid r t a u v)
    (a0 : u i=t) (a1 : u (i+1)=t) (a2 : u (i+2)=t) (a3 : u (i+3)=t) :
    seam r t a u i := by
  have f:=s.edge i a0 a1
  have g:=s.edge (i+1) a1 a2
  have k:=s.edge (i+2) a2 a3
  have h:=s.triple i
  have q:=step s i
  have e : t*(3*r-1)+t=3*(r*t) := by grind
  simp only [Nat.add_assoc,Nat.reduceAdd] at g h k
  rw [a1,e] at h
  rw [a2,a1] at q
  unfold seam
  simp only [Int.mul_assoc] at f g k
  omega

theorem equal (s : Grid r t a u v) (l : 256*(k:Int)≤r)
    (z : 16*total (norm v) i 3<(k:Int)) (a0 : u i=u (i+1)) (a1 : u (i+1)=u (i+2)) :
    u i=t := by
  have x:=s.raw i;have y:=s.raw (i+1);have w:=s.raw (i+2)
  have e:=s.triple i
  have p:=pos v i;have q:=pos v (i+1);have g:=pos v (i+2)
  simp only [total,Int.add_zero,Nat.add_assoc,Nat.reduceAdd] at z
  have h : (3*r-1)*(t-u i)=v i+v (i+1)+v (i+2) := by grind
  have m:=s.hr
  by_cases b : t<u i
  · have :=Int.mul_le_mul_of_nonneg_left (show t-u i≤ -1 by omega) (show 0≤3*r-1 by omega)
    rw [Int.mul_neg,Int.mul_one] at this;omega
  by_cases b0 : u i<t
  · have :=Int.mul_le_mul_of_nonneg_left (show 1≤t-u i by omega) (show 0≤3*r-1 by omega)
    rw [Int.mul_one] at this;omega
  omega

theorem floor (s : Grid r t a u v) (x : v i=0) (y : v (i+1)=0) (z : v (i+2)=0) :
    t≤u (i+1) := by
  have h:=s.tr;have l:=s.hr;have b:=s.hu (i+1)
  have d:=s.triple i
  have g:=s.raw i;have p:=s.raw (i+1);have q:=s.raw (i+2)
  by_cases f : u (i+1)<t
  · by_cases m : u i+u (i+1)+u (i+2)<3*t
    · have :=Int.mul_le_mul_of_nonneg_left (show u i+u (i+1)+u (i+2)≤3*t-1 by omega)
        (show 0≤r by omega)
      grind
    have :=Int.mul_le_mul_of_nonneg_left (show 3*t≤u i+u (i+1)+u (i+2) by omega)
      (show 0≤r by omega)
    grind
  omega

theorem plain (s : Grid r t a u v) (x : v i=0) (y : v (i+1)=0) (z : v (i+2)=0)
    (l : t≤u i) (h : t≤u (i+2)) : u (i+1)=t := by
  have f:=floor s x y z
  have e:=s.triple i;have a0:=s.raw i;have a1:=s.raw (i+1);have a2:=s.raw (i+2)
  have :=Int.mul_le_mul_of_nonneg_left (Int.add_le_add l h) (show 0≤r by have :=s.hr;omega)
  by_cases b : t<u (i+1)
  · have :=Int.mul_pos (show 0<r-1 by have :=s.hr;omega) (show 0<u (i+1)-t by omega)
    grind
  omega

theorem quiet (s : Grid r t a u v) (l : k=1 ∨ 256*(k:Int)≤r)
    (b : 1≤k) (w : 256*total (norm v) i (9*k)<(k:Int)*k) :
    ∃ j, i≤j ∧ j<i+9*k ∧ seam r t a u j := by
  rcases l with h|h
  · subst k
    have low (j : Nat) (e : i≤j) (f : j≤i+7) : v j=0 := by
      have :=unit v e (show j<i+9*1 by omega)
      have :=pos v j;omega
    have L (j : Nat) (e : i≤j) (f : j≤i+5) : t≤u (j+1) :=
      floor s (low j e (by omega)) (low _ (by omega) (by omega)) (low _ (by omega) (by omega))
    have H (j : Nat) (e : i+1≤j) (f : j≤i+4) : u (j+1)=t := by
      apply plain s (low _ (by omega) (by omega)) (low _ (by omega) (by omega))
        (low _ (by omega) (by omega))
      · have :=L (j-1) (by omega) (by omega);rwa [Nat.sub_add_cancel (by omega)] at this
      · exact L (j+1) (by omega) (by omega)
    exact ⟨i+2,by omega,by omega,four s (H (i+1) (by omega) (by omega))
      (H (i+2) (by omega) (by omega)) (H (i+3) (by omega) (by omega)) (H (i+4) (by omega) (by omega))⟩
  obtain ⟨j,e,f,z⟩:=average v i k b w
  have n0:=nn (norm v) (fun p=>(pos v p).1) j 5
  have n1:=nn (norm v) (fun p=>(pos v p).1) (j+3*k) 5
  have low (x : Nat) (l : j≤x) (g : x≤j+2) : 16*total (norm v) x 3<(k:Int) := by
    have :=part v l (show x+3≤j+5 by omega);omega
  have H (x : Nat) (l : j≤x) (g : x≤j+2) : u (x+1)=u (x+2) := by
    apply flat s h b (low x l g)
    · have :=unit v (show j+3*k≤x+3*k by omega) (show x+3*k<j+3*k+5 by omega);omega
    · have :=part v (show i≤x by omega) (show x+(3*k+3)≤i+9*k by omega);omega
  have a1:=H j (by omega) (by omega)
  have a2:=H (j+1) (by omega) (by omega)
  have a3:=H (j+2) (by omega) (by omega)
  have a0:=equal s h (low (j+1) (by omega) (by omega)) a1 a2
  exact ⟨j+1,by omega,by omega,four s a0 (a1.symm.trans a0)
    (a2.symm.trans (a1.symm.trans a0)) (a3.symm.trans (a2.symm.trans (a1.symm.trans a0)))⟩
end E612.Alder
