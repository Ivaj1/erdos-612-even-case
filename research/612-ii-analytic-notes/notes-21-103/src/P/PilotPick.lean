import SprayTwo
namespace E612.Pilot
open Endpoint Harbor
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
set_option linter.unusedVariables false
variable {r L x y z R i j k T p q w A B P n : Int} {K : Rat}

def threshold (T P n : Int) : Rat :=
  (if n<3*T-P then 2 else 3)*(n:Rat)*(n+1)
def costQ (T P : Int) (K : Rat) (n : Int) : Rat :=
  max (P:Rat) (3*(T:Rat)-n)+3*(n:Rat)+K/(n:Rat)
def choose (T P : Int) (K : Rat) (n : Int) : Nat → Int
 | 0 => n
 | m+1 => if K≤threshold T P n then n else choose T P K (n+1) m

def optimum (T P : Int) (K : Rat) := choose T P K 6 13

theorem scan (lo : 6≤n) (pre : n=6 ∨ threshold T P (n-1)≤K) (m : Nat)
    (cap : n+(m:Int)=19) (hi : K≤729) :
    let j := choose T P K n m
    6≤j ∧ (j=6 ∨ threshold T P (j-1)≤K) ∧ K≤threshold T P j := by
  induction m generalizing n with
  | zero =>
    have : n=19 := by omega
    rw [choose]
    exact ⟨lo,pre,by rw [this];unfold threshold;split <;> grind⟩
  | succ m ih =>
    rw [choose];split
    · exact ⟨lo,pre,by assumption⟩
    apply ih (by omega) _ (by omega)
    right;rw [show n+1-1=n by omega];grind

theorem scissor (A B C K : Rat) (pa : 0<A) (pb : 0<B)
    (pay : 0≤(B-A)*(C*A*B-K)) :
    K/A-K/B≤C*(B-A) := by
  have a := Rat.div_mul_cancel (a:=K) (b:=A) (by grind)
  have b := Rat.div_mul_cancel (a:=K) (b:=B) (by grind)
  have := congrArg (fun x => x*B) a
  have := congrArg (fun x => x*A) b
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pa pb)
  grind

theorem qdiff (qn : 6≤n) (lt : n<q) (hi : K≤threshold T P n) :
    costQ T P K n ≤ costQ T P K q := by
  have f : 6≤(n:Rat) := Rat.intCast_le_intCast.mpr qn
  have g : (n:Rat)+1≤q := by have := Rat.intCast_le_intCast.mpr (show n+1≤q by omega);grind
  have p1 : 0<(n:Rat) := by grind
  have p2 : 0<(q:Rat) := by grind
  have e := nn (Rat.le_of_lt p1) (show 0≤(q:Rat)-n-1 by grind)
  unfold threshold at hi
  unfold costQ
  simp only [Rat.max_def]
  split at hi
  · have u := nn (show 0≤(q:Rat)-n by grind) (show 0≤2*(n:Rat)*q-K by grind)
    have := scissor n q 2 K p1 p2 (by grind)
    grind
  next v =>
    have := Rat.intCast_le_intCast.mpr (show 3*T-P≤n by omega)
    have u := nn (show 0≤(q:Rat)-n by grind) (show 0≤3*(n:Rat)*q-K by grind)
    have := scissor n q 3 K p1 p2 (by grind)
    grind

theorem qback (qq : 6≤q) (lt : q<n) (lo : threshold T P (n-1)≤K) :
    costQ T P K n ≤ costQ T P K q := by
  have f : 6≤(q:Rat) := Rat.intCast_le_intCast.mpr qq
  have g : (q:Rat)+1≤n := by have := Rat.intCast_le_intCast.mpr (show q+1≤n by omega);grind
  have p1 : 0<(n:Rat) := by grind
  have p2 : 0<(q:Rat) := by grind
  have e := nn (Rat.le_of_lt p1) (show 0≤(n:Rat)-q-1 by grind)
  unfold threshold at lo
  unfold costQ
  simp only [Rat.max_def]
  split at lo
  next v =>
    have := Rat.intCast_le_intCast.mpr (show n≤3*T-P by omega)
    have u := nn (show 0≤(n:Rat)-q by grind) (show 0≤K-2*(n:Rat)*q by grind)
    have := scissor n q 2 K p1 p2 (by grind)
    grind
  · have u := nn (show 0≤(n:Rat)-q by grind) (show 0≤K-3*(n:Rat)*q by grind)
    have := scissor n q 3 K p1 p2 (by grind)
    grind

theorem best (T P : Int) (qq : 6≤q) (hi : K≤729) :
    costQ T P K (optimum T P K) ≤ costQ T P K q := by
  have h := scan (T:=T) (P:=P) (n:=6) (by decide) (Or.inl rfl) 13 (by decide) hi
  unfold optimum
  by_cases l : choose T P K 6 13<q
  · exact qdiff h.1 l h.2.2
  by_cases k : choose T P K 6 13=q
  · rw [k];grind
  exact qback qq (by omega) (h.2.1.resolve_left (by omega))
end E612.Pilot
