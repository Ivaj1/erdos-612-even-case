import AlderQuiet
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

open Quoin
def widthAt (w : Nat → Pt) (i : Nat) := (w i).a
def exc (w : Nat → Pt) (i : Nat) := (w i).u
def raw (r : Int) (w : Nat → Pt) (i : Nat) := (w i).a-r*(w i).u
structure Data (r t : Int) (w : Nat → Pt) : Prop where
  range : Range r t
  tr : t≤r
  small : t≤21
  ok : ∀ i, Good r t (w i)
  link : line r t w

theorem grid (h : Data r t w) : Grid r t (widthAt w) (exc w) (raw r w) := by
  have hr:=h.range.hr;have ht:=h.range.ht
  refine ⟨hr, ht,h.tr,?_,fun i=> (h.ok _).2.2.1,fun i=>(h.link i).2.1,fun i=>rfl,?_⟩
  · intro i
    have :=Int.mul_le_mul_of_nonneg_right h.small (show 0≤3*r-1 by omega)
    exact Int.le_trans (h.ok i).2.1 (by omega)
  intro i x y
  have g:=(h.link i).2.2
  unfold Large.tax at g
  unfold exc at x y
  unfold widthAt
  rw [x,y] at g
  rw [Int.sub_mul] at g
  omega

theorem base (h : Data r t w) (ok : ¬ Counter r t) (i m : Nat) :
    -(568*r)≤total (widthAt w) (i+2) m-t*r*(m:Int) := by
  obtain ⟨s,j,u⟩:=strip h.link (i+1) m
  have hr:=h.range.hr;have ht:=h.range.ht
  have a:=canonical h.range (j:=0) (by decide) (by have :=degree h.range;omega)
  have hh:=degree h.range
  have q:=Int.mul_le_mul_of_nonneg_right h.small (show 0≤3*r-1 by omega)
  have e : fee r t s=total (widthAt w) (i+2) m-t*r*(m:Int):=u
  rw [←e]
  by_cases g : fee r t s≤ -(568*r)-1
  · have nz : s≠[] := by intro b;rw [b] at g;simp [fee] at g;omega
    have y:=reLeft (enlarge (h.ok i) (h.link i)) j nz
    have x:=reRight (enlarge (h.ok _) (h.link (i+1+m)).rev) y nz
    obtain ⟨c,v,g0⟩:=closeArc (b:=t*(3*r-1)) h.range (h.ok _) (h.ok _) (h.ok _) (h.ok _) x (by omega)
    have :=(universal h.range).mp ok _ _ _ _ _ v
    have :=a.cap
    unfold refund at *
    omega
  omega

theorem divergence (h : Data r t w) (i m : Nat) :
    total (raw r w) (i+1) m=
      -(3*r-1)*(total (widthAt w) (i+1) m-t*r*(m:Int))+
      r*(widthAt w (i+1)-widthAt w i-widthAt w (i+m+1)+widthAt w (i+m)) := by
  induction m generalizing i with
  | zero => simp [total];grind
  | succ m ih =>
    have g:=ih (i+1)
    rw [show i+1+m=i+(m+1) by omega] at g
    rw [total,g,total]
    have :=congrArg (r*·) (h.link i).2.1
    simp only [raw,widthAt,Int.natCast_succ] at *
    grind

theorem cap (h : Data r t w) (ok : ¬Counter r t) (i m : Nat) :
    total (raw r w) (i+2) m≤2000*(r*r) := by
  rw [show i+2=i+1+1 by omega,divergence h]
  have hr:=h.range.hr
  have b:=Int.mul_le_mul_of_nonneg_left (base h ok i m) (show 0≤3*r-1 by omega)
  have g:=grid h
  have s (x : Nat) : 1≤widthAt w x:= (h.ok _).1
  have c : widthAt w (i+1+1)-widthAt w (i+1)-widthAt w (i+1+m+1)+widthAt w (i+1+m)≤252*r := by
    have :=g.bound (i+1+1);have :=g.bound (i+1+m);have :=s (i+1);have :=s (i+1+m+1);omega
  have :=Int.mul_le_mul_of_nonneg_left c (show 0≤r by omega)
  have :=Int.mul_nonneg (show 0≤r by omega) (show 0≤r by omega)
  grind

theorem samePt {X Y : Pt} (h : Good r t X) (g : Good r t Y)
    (f : X.a=Y.a) (e : X.u=Y.u) : X=Y := by
  have p:=h.2.2.1
  have a:=h.2.2.2.2.2;have b:=g.2.2.2.2.2
  rw [←e,←f] at b
  have k : X.k=Y.k := by
    by_cases u : X.k<Y.k
    · have :=Int.mul_le_mul_of_nonneg_right (show X.k≤Y.k-1 by omega) (show 0≤X.u by omega);omega
    by_cases v : Y.k<X.k
    · have :=Int.mul_le_mul_of_nonneg_right (show Y.k≤X.k-1 by omega) (show 0≤X.u by omega);omega
    omega
  cases X; cases Y; simp_all only

theorem between (h : Data r t w) (ok : ¬Counter r t)
    (l : seam r t (widthAt w) (exc w) i) (z : seam r t (widthAt w) (exc w) (i+m)) :
    total (raw r w) (i+1) m≤0 := by
  obtain ⟨l1,l2,l3,l4⟩:=l
  obtain ⟨z1,z2,z3,z4⟩:=z
  have a:=samePt (h.ok i) (h.ok (i+m)) (l1.trans z1.symm) (l3.trans z3.symm)
  have b:=samePt (h.ok (i+1)) (h.ok (i+m+1)) (l2.trans z2.symm) (l4.trans z4.symm)
  obtain ⟨s,g,e⟩:=strip h.link i m
  rw [←a,←b] at g
  have f : 0≤fee r t s:=by
    by_cases p : s=[]
    · simp [p,fee]
    exact noClosed ok g p
  have k : 0≤total (widthAt w) (i+1) m-t*r*(m:Int):=e ▸ f
  have :=Int.mul_nonneg (show 0≤3*r-1 by have :=h.range.hr;omega) k
  rw [divergence h,l1,l2,z1,z2]
  grind
end E612.Alder
