import SprigLimit
namespace E612.Sprig
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

open Alder (Data cut plus minus raw later ledger reserve)

def adjusted (v P : Seq) : Seq := fun i=>v i+P (i+1)-P i
def Width (P : Seq) (b : Int) := ∀ i j, P i-P j≤b

theorem sumPrice (v P : Seq) (i n : Nat) :
    total (adjusted v P) i n=total v i n+P (i+n)-P i := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,ih,show i+1+n=i+(n+1) by omega]; unfold adjusted;omega

theorem flank {P : Seq} (g : Width P b) (v : Seq) (i n : Nat) :
    total (minus (adjusted v P)) i (2*n)≤total (minus v) i (2*n)+n*b := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    have h:=ih (i+1+1)
    have p:=g i (i+1);have q:=g i i
    have u:=g (i+1) (i+1+1);have s:=g i (i+1+1)
    have x : minus (adjusted v P) i+minus (adjusted v P) (i+1)≤
        minus v i+minus v (i+1)+b := by simp only [adjusted,minus];omega
    rw [show 2*(n+1)=2*n+1+1 by omega,total,total,total,total,
        Int.natCast_succ,Int.add_mul,Int.one_mul];omega

theorem penalty {P : Seq} (g : Width P b) (h : cut (adjusted v P) i (2*l) m (2*l)) :
    total (plus v) (i+2*l) m≤total (minus v) i (2*l+m+2*l)+(2*(l:Int)+1)*b := by
  unfold cut at h
  rw [HalfCore.join,HalfCore.join] at h ⊢
  have x:=(ledger (adjusted v P) (i+2*l) m).1
  rw [sumPrice] at x
  have y:=(ledger v (i+2*l) m).1
  have a:=flank g v i l;have c:=flank g v (i+(2*l+m)) l
  have z:=g (i+2*l) (i+2*l+m)
  rw [Int.add_mul,Int.one_mul,Int.mul_assoc]
  omega

theorem barrier (size : 407*(m:Int)+23≤r) (lo : 1≤m) (short : 5*k≤m) :
    ∃ w, Data r 9 w ∧ Alternate r w ∧ (∀ i,w (i+(6*m+6))=w i) ∧
      ∀ P b l, Width P b → l≤6*k →
        cut (adjusted (raw r w) P) (3+(6*k-l)) l (6*(m-2*k)) l →
        ((m:Int)-5*k)*(2*r+24)+88*k≤(6*(k:Int)+1)*b := by
  obtain ⟨w,g,a,p,c,_,e,_⟩:=obstruction (r:=r) (m:=m) (k:=k) (by omega) size lo short
  refine ⟨w,g,a,p,?_⟩
  intro P b l hb hl h
  have f0:=reserve hl 3 _ h
  rw [show 6*k=2*(3*k) by omega] at f0
  have f:=penalty hb f0
  rw [show 2*(3*k)=6*k by omega] at f
  rw [show 6*k+6*(m-2*k)+6*k=6*m by omega,c,e,
      show ((m-2*k:Nat):Int)=m-2*(k:Int) by omega,
      show ((3*k:Nat):Int)=3*(k:Int) by omega] at f
  grind
end E612.Sprig
