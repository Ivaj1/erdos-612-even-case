import JuniperTag
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
variable {N : Threshold} {M : Mark} {f : Nat → Pt}

def price (r t : Int) (W : Cost) (M : Mark) (X Y Z : Pt) :=
  W X.a Y.a+if r<Y.k then min 0 (M Y Z-gain r t W X.a Y.a Z.a) else M X Y

theorem transfer (H : Range r t) (q : Slim r t) (T : Half r t h W N) (z : 0≤h)
    (l : Highest r t h N M) (a : Good r t A) (b : Good r t B)
    (v : Check r t A X Y) (w : Check r t X Y Z) (e : Check r t Y Z B) :
    price r t W M X Y Z-price r t W M Y Z B≤Y.a-t*r := by
  unfold price
  by_cases p : Y.k≤r
  · obtain ⟨l1,l2⟩:=payLow H q T z l p a b v w e
    have :=tagZero l p Z
    unfold gain at *
    repeat' first | split | omega
  have :=nextLow w e (by omega)
  unfold gain
  repeat' first | split | omega

def ledger (r t : Int) (W : Cost) (M : Mark) (f : Nat → Pt) (i : Nat) :=
    price r t W M (f (i+1)) (f (i+2)) (f (i+3))

theorem totalCost (H : Range r t) (q : Slim r t) (T : Half r t h W N) (z : 0≤h)
    (l : Highest r t h N M) (w : line r t f) (g : ∀ i, Good r t (f i)) (i n : Nat) :
    ledger r t W M f i-ledger r t W M f (i+n)≤
    total (fun j=>(f j).a) (i+2) n-t*r*(n:Int) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    have c : ledger r t W M f i-ledger r t W M f (i+1)≤(f (i+2)).a-t*r :=
      transfer H q T z l (g i) (g _) (w i) (w (i+1)) (w (i+2))
    have p:=ih (i+1)
    rw [total,Int.natCast_succ,Int.mul_add,Int.mul_one]
    rw [show i+1+n=i+(n+1) by omega] at p
    rw [show i+2+1=i+1+2 by omega]
    omega

theorem settled (H : Range r t) (q : Slim r t) (T : Half r t h W N) (z : 0≤h) :
    ¬Counter r t := by
  intro e
  have :=degree H
  have u:=Int.mul_le_mul_of_nonneg_left (show r≤3*r-1 by have :=H.hr;omega)
    (show 0≤t by have :=H.ht;omega)
  obtain ⟨M,l⟩:=tag z r t N
  obtain ⟨f,n,w,g,y⟩:=fromWord e (b:=5*(t*(3*r-1))+h+1) (by omega)
  have c:=totalCost H q T z l w g 0 n
  have bound (i : Nat) :
      -3*(t*(3*r-1))≤ledger r t W M f i ∧ ledger r t W M f i≤2*(t*(3*r-1))+h := by
    have :=T.base (f (i+1)).a (f (i+2)).a ⟨(g _).1,(g _).2.1⟩ ⟨(g _).1,(g _).2.1⟩
    have :=T.base (f (i+2)).a (f (i+3)).a ⟨(g _).1,(g _).2.1⟩ ⟨(g _).1,(g _).2.1⟩
    have :=tagBounds l z (f (i+1)) (f (i+2))
    have :=tagBounds l z (f (i+2)) (f (i+3))
    have :=(g (i+2)).1;unfold ledger price gain;split <;> omega
  have :=bound 0;have :=bound (0+n)
  change ledger r t W M f 0-ledger r t W M f (0+n)≤total (fun a=>(f a).a) 2 n-t*r*(n:Int) at c
  omega

def Accounts (r t h : Int) := ∃ W N, Half r t h W N

theorem exactTest (H : Range r t) (q : Slim r t) (g : cover r t h) (z : 0≤h) :
    ¬Counter r t ↔ Accounts r t h := by
  constructor
  · intro u;obtain ⟨W,N,a,_⟩:=compress H q g z u;exact ⟨W,N,a⟩
  rintro ⟨W,N,k⟩;exact settled H q k z

theorem uniform (H : Range r t) (q : Slim r t) :
    ¬Counter r t ↔ Accounts r t ((3*t+1)/2) :=
  exactTest H q (general H q) (by have :=H.ht;omega)

theorem nine (s : 16≤r) : Birch.Packing r 9 ↔ Accounts r 9 14 := by
  rw [←Birch.pack (by omega) (by omega)]
  refine exactTest ⟨by omega,by decide⟩ ?_ (capNine s) (by decide)
  have :=Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤r by omega)
  unfold Slim;grind

theorem twelve : Birch.Packing 12 10 ↔ Accounts 12 10 15 := by
  rw [←Birch.pack (by decide) (by decide)]
  exact exactTest ⟨by decide,by decide⟩ (by unfold Slim;decide) capTen (by decide)
end E612.Juniper
