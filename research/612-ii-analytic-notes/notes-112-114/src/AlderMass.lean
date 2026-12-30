import QuoinClose
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

def norm (v : Seq) (i : Nat) := max (v i) (-v i)
def plus (v : Seq) (i : Nat) := max 0 (v i)
def minus (v : Seq) (i : Nat) := max 0 (-v i)

theorem pos (v : Seq) (i : Nat) : 0≤norm v i ∧ -norm v i≤v i ∧ v i≤norm v i := by
  unfold norm;omega

theorem nn (f : Seq) (s : ∀ i, 0≤f i) (i k : Nat) : 0≤total f i k := by
  induction k generalizing i with
  | zero => exact Int.le_refl _
  | succ k ih => exact Int.add_nonneg (s _) (ih _)

theorem sub (f : Seq) (s : ∀ i, 0≤f i) (a : i≤j) (b : j+m≤i+n) :
    total f j m ≤ total f i n := by
  have e : n=(j-i)+(m+(i+n-(j+m))) := by omega
  rw [e,join,show i+(j-i)=j by omega,join]
  have :=nn f s i (j-i)
  have :=nn f s (j+m) (i+n-(j+m));omega

theorem part (v : Seq) (a : i≤j) (b : j+m≤i+n) :
    total (norm v) j m ≤ total (norm v) i n :=
  sub _ (fun x=>(pos v x).1) a b

theorem unit (v : Seq) (a : i≤j) (b : j<i+n) :
    norm v j≤total (norm v) i n := by
  simpa [total] using part v (m:=1) a b

theorem ledger (v : Seq) (i n : Nat) :
    total (plus v) i n-total (minus v) i n=total v i n ∧
    total (plus v) i n+total (minus v) i n=total (norm v) i n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ k ih =>
    have :=ih (i+1)
    simp only [total]
    have h : plus v i-minus v i=v i ∧ plus v i+minus v i=norm v i := by
      unfold plus minus norm; omega
    omega

theorem rectangle (f : Seq) (i k m : Nat) :
    total (fun x=>total f x m) i k=total (fun x=>total f x k) i m := by
  have sum (g h : Seq) (i k : Nat) :
      total (fun x=>g x+h x) i k=total g i k+total h i k := by
    induction k generalizing i with
    | zero => simp [total]
    | succ k ih => rw [total,total,total,ih];omega
  induction m generalizing i with
  | zero =>
    simp only [total]
    have foo (i k : Nat) : total (fun _=>0) i k=0 := by
      induction k generalizing i with
      | zero => rfl
      | succ k ih => rw [total,ih];rfl
    exact foo _ _
  | succ m ih =>
    simp only [total]
    rw [sum f (fun x=>total f (x+1) m) i k,← ih]
    have e:=Large.shift (fun x=>total f x m) i k
    exact congrArg (total f i k+·) e

theorem average (v : Seq) (i k : Nat) (l : 1≤k)
    (e : 256 * total (norm v) i (9*k)<(k:Int)*k) :
    ∃ j, i≤j ∧ j<i+k ∧
     16*(total (norm v) j 5+total (norm v) (j+3*k) 5)<(k:Int) := by
  let f:=norm v
  let B:=total f i (9*k)
  have col (s j m : Nat) (u : i≤s) (b : s+m+k≤i+9*k) (y : m≤5) :
      total (fun x=>total f x k) s m ≤ (m:Int)*B := by
    induction m generalizing s with
    | zero => simp [total]
    | succ m ih =>
      have a:=ih (s+1) (by omega) (by omega) (by omega)
      have z : total f s k≤B := part v u (by omega)
      rw [total,Int.natCast_succ,Int.add_mul,Int.one_mul];omega
  by_cases g : ∃ j, i≤j ∧ j<i+k ∧ 16*(total f j 5+total f (j+3*k) 5)<(k:Int)
  · exact g
  have cut (s m : Nat) (a : i≤s) (b : s+m≤i+k) :
      (m:Int)*k≤16*(total (fun x=>total f x 5) s m+
        total (fun x=>total f x 5) (s+3*k) m) := by
    induction m generalizing s with
    | zero => simp [total]
    | succ m ih =>
      have c:=ih (s+1) (by omega) (by omega)
      have d : (k:Int)≤16*(total f s 5+total f (s+3*k) 5) := by
        by_cases y : 16*(total f s 5+total f (s+3*k) 5)<(k:Int)
        · exact False.elim (g ⟨s,a,by omega,y⟩)
        omega
      rw [total,show total (fun x=>total f x 5) (s+3*k) (m+1)=total f (s+3*k) 5+total (fun x=>total f x 5) (s+3*k+1) m from rfl,Int.natCast_succ,Int.add_mul,Int.one_mul,
          show s+3*k+1=s+1+3*k by omega];omega
  have h:=cut i k (by omega) (by omega)
  rw [rectangle,rectangle f (i+3*k)] at h
  have r0:=col i 0 5 (by omega) (by omega) (by omega)
  have r1:=col (i+3*k) 0 5 (by omega) (by omega) (by omega)
  have : 256*B<(k:Int)*k:=e
  have : 0≤B:=nn _ (fun q=>(pos v q).1) _ _
  omega
end E612.Alder
