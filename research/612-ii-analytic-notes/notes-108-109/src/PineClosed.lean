import PineBill
namespace E612.Pine
open Large Quoin Cedar Juniper
open HalfCore (total)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt} {W : Cost} {M : Mark}
variable {D : Box} {f : Nat → Pt}
theorem transfer (H : Range r t) (T : Rule r t h W D) (z : 0≤h)
    (l : Best r D M) (a : Good r t X) (b : Good r t B)
    (w : Check r t X Y Z) (e : Check r t Y Z B) :
    price r t W M X Y Z-price r t W M Y Z B≤Y.a-t*r := by
  unfold price
  by_cases p : Y.k≤r
  · obtain ⟨l1,l2⟩:=coverLow H z T l p a b w e
    have :=(bestBand z T l Y Z).2.2 p
    unfold gain at *
    repeat' first | split | omega
  have :=nextLow w e (by omega)
  unfold gain
  repeat' first | split | omega

def account (r t : Int) (W : Cost) (M : Mark) (f : Nat → Pt) (i : Nat) :=
    price r t W M (f (i+1)) (f (i+2)) (f (i+3))

theorem totalCost (H : Range r t) (T : Rule r t h W D) (z : 0≤h)
    (l : Best r D M) (w : line r t f) (g : ∀ i, Good r t (f i)) (i n : Nat) :
    account r t W M f i-account r t W M f (i+n)≤
    total (fun j=>(f j).a) (i+2) n-t*r*(n:Int) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    have c : account r t W M f i-account r t W M f (i+1)≤(f (i+2)).a-t*r :=
      transfer H T z l (g _) (g _) (w (i+1)) (w (i+2))
    have p:=ih (i+1)
    rw [total,Int.natCast_succ,Int.mul_add,Int.mul_one]
    rw [show i+1+n=i+(n+1) by omega] at p
    rw [show i+2+1=i+1+2 by omega]
    omega

theorem closed (H : Range r t) (T : Rule r t h W D) (z : 0≤h) :
    ¬Counter r t := by
  intro e
  have :=degree H
  have u:=Int.mul_le_mul_of_nonneg_left (show r≤3*r-1 by have :=H.hr;omega)
    (show 0≤t by have :=H.ht;omega)
  obtain ⟨M,l⟩:=best z T
  obtain ⟨f,n,w,g,y⟩:=fromWord e (b:=5*(t*(3*r-1))+h+1) (by omega)
  have c:=totalCost H T z l w g 0 n
  have bound (i : Nat) :
      -3*(t*(3*r-1))≤account r t W M f i ∧ account r t W M f i≤2*(t*(3*r-1))+h := by
    have :=T.base (f (i+1)).a (f (i+2)).a ⟨(g _).1,(g _).2.1⟩ ⟨(g _).1,(g _).2.1⟩
    have :=T.base (f (i+2)).a (f (i+3)).a ⟨(g _).1,(g _).2.1⟩ ⟨(g _).1,(g _).2.1⟩
    have :=bestBand z T l (f (i+1)) (f (i+2))
    have :=bestBand z T l (f (i+2)) (f (i+3))
    have :=(g (i+2)).1;unfold account price gain;split <;> omega
  have :=bound 0;have :=bound (0+n)
  change account r t W M f 0-account r t W M f (0+n)≤total (fun a=>(f a).a) 2 n-t*r*(n:Int) at c
  omega

end E612.Pine
