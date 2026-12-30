import SprigExpense
namespace E612.Sprig
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

open Alder (Data raw)
def cross (w : Nat → Pt) (i : Nat) := (w i).a-(w (i+2)).a
def axle (w : Nat → Pt) (i : Nat) :=
  (w (i+1)).u+2*(w (i+4)).u+(w (i+7)).u
def side (w : Nat → Pt) (i : Nat) :=
  (w (i+2)).u+(w (i+3)).u+(w (i+5)).u+(w (i+6)).u
def score (r t : Int) (w : Nat → Pt) (i : Nat) :=
  r*(axle w i+2*side w i-12*t)+4*t-side w i
def ribbon (v : Seq) (i n : Nat) :=
  v (i+1)-v (i+n+1)-2*total v (i+1) n

theorem motion (h : Data r t w) (i : Nat) :
    cross w (i+6)-cross w i=side w i-axle w i ∧
    (w (i+7)).a-(w (i+1)).a=(w (i+3)).u+(w (i+6)).u-(w (i+5)).u-(w (i+2)).u ∧
    ribbon (raw r w) i 6=score r t w i := by
  have a:=(h.link i).2.1
  have b:=(h.link (i+1)).2.1
  have c:=(h.link (i+2)).2.1
  have d:=(h.link (i+3)).2.1
  have e:=(h.link (i+4)).2.1
  have f:=(h.link (i+5)).2.1
  have g:=(h.link (i+6)).2.1
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c d e f g
  simp only [ribbon,raw,total,score,side,axle,cross,Nat.add_assoc,Nat.reduceAdd]
  constructor
  · omega
  constructor
  · omega
  have s : 2*((w (i+1)).a+(w (i+2)).a+(w (i+3)).a+(w (i+4)).a+
      (w (i+5)).a+(w (i+6)).a) - (w (i+1)).a + (w (i+7)).a =
      4*(t*(3*r-1))+(w (i+2)).u+(w (i+3)).u+(w (i+5)).u+(w (i+6)).u:=by omega
  grind

theorem combine (v : Seq) (i n k : Nat) :
    ribbon v i (n+k)=ribbon v i n+ribbon v (i+n) k := by
  unfold ribbon
  rw [HalfCore.join,show i+1+n=i+n+1 by omega,show i+(n+k)+1=i+n+k+1 by omega]
  omega

theorem project (h : Data r t w) (F : Int → Int → Int) (i n : Nat)
    (pay : ∀ j, j<n → F (cross w (i+6*j+6)) (w (i+6*j+7)).a -
      F (cross w (i+6*j)) (w (i+6*j+1)).a ≤score r t w (i+6*j)) :
    F (cross w (i+6*n)) (w (i+6*n+1)).a-F (cross w i) (w (i+1)).a ≤
    ribbon (raw r w) i (6*n) := by
  induction n with
  | zero => simp [ribbon,total]
  | succ n ih =>
    have x:=ih (fun j f=>pay j (by omega))
    have z:=pay n (by omega)
    rw [show 6*(n+1)=6*n+6 by omega,combine,(motion h (i+6*n)).2.2,
        show i+(6*n+6)=i+6*n+6 by omega,show i+6*n+6+1=i+6*n+7 by omega]
    omega

theorem nonloss (h : Data r t w) (F : Int → Int → Int)
    (perw : ∀ i, w (i+n)=w i)
    (pay : ∀ j, j<n → F (cross w (6*j+6)) (w (6*j+7)).a -
      F (cross w (6*j)) (w (6*j+1)).a ≤score r t w (6*j)) :
    total (raw r w) 0 n≤0 := by
  have q:=project h F 0 n (by simpa using pay)
  have e (i) : w (6*n+i)=w i := by
    rw [show 6*n+i=i+n+n+n+n+n+n by omega]
    repeat rw [perw]
  have p : per n (raw r w):=by intro i;unfold raw;rw [perw]
  have g : total (raw r w) 1 (6*n)=6*total (raw r w) 0 n := by
    rw [Nat.mul_comm]
    simpa using HalfCore.laps p 1 6
  have a : cross w (6*n)=cross w 0:= by
    unfold cross
    have z:=e 0
    simp only [Nat.add_zero] at z
    rw [z,e, Nat.zero_add]
  simp only [ribbon,Nat.zero_add,a,e,g] at q
  simp only [raw,e] at q
  omega
end E612.Sprig
