import AshDouble
import QuoinGate
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin
theorem loops (p : Counter r t) (h : 0<b) :
    ∃ (v : Nat → Pt) (n : Nat), line r t v ∧ (∀ j, Good r t (v j)) ∧
    total (fun j=>(v j).a) 2 (6*n)-t*r*((6*n:Nat):Int)≤ -b := by
  obtain ⟨n,a,u,k,ha,hu,size,pos,g,ct,m⟩:=p
  have f (i : Nat) : ∃ c, HalfCore.Contact r (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) c := ct i
  let c (i : Nat) := Classical.choose (f i)
  have hc (i : Nat) : HalfCore.Contact r (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) (c i) := Classical.choose_spec (f i)
  let v (i : Nat) : Pt := ⟨a i,u i,c (i+n-1)⟩
  have good (j : Nat) : Good r t (v j) := by
    have e:=hc (j+n-1)
    rw [show j+n-1+1=j+n by omega,ha,hu] at e
    unfold HalfCore.Contact at e
    have lo : 1≤c (j+n-1) := by
      by_cases l : c (j+n-1)≤0
      · have d := Int.mul_nonneg (show 0≤-c (j+n-1) by omega) (show 0≤u j by have :=pos j;omega)
        rw [Int.neg_mul] at d
        have :=size j;omega
      omega
    exact ⟨(size j).1,(size j).2,pos j,lo,e.2.2.1,e.1,e.2.1⟩
  have w : line r t v := by
    intro i
    refine ⟨good _,g i,?_⟩
    have e:=hc (i+n)
    rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,ha,ha,ha,hu,hu,hu] at e
    simp only [Large.tax,v,show i+1+n-1=i+n by omega]
    exact e.2.2.2
  refine ⟨v,n*b.toNat,w,good,?_⟩
  change total a 2 (6*(n*b.toNat))-t*r*((6*(n*b.toNat):Nat):Int)≤ -b
  rw [show 6*(n*b.toNat)=n*(6*b.toNat) by rw [Nat.mul_left_comm]]
  rw [HalfCore.laps ha,Int.natCast_mul,Int.natCast_mul,Int.toNat_of_nonneg (by omega)]
  simp only [show ((6:Nat):Int)=6 by decide]
  have :=Int.mul_le_mul_of_nonneg_right (show total a 0 n+1≤t*r*n by omega) (show 0≤b by omega)
  grind


theorem slice {v : Nat → Pt} (h : line r t v) (i n : Nat) :
    ∃ s : List Pt, s.length=n ∧ Scan r t (v i) (v (i+1)) s (v (i+n)) (v (i+n+1)) ∧
      fee r t s=total (fun j=>(v j).a) (i+1) n-t*r*(n:Int) := by
  induction n generalizing i with
  | zero => exact ⟨[],rfl,⟨rfl,rfl⟩,by simp [total,fee]⟩
  | succ n ih =>
    obtain ⟨s,k,g,f⟩:=ih (i+1)
    rw [show i+1+n=i+(n+1) by omega] at g
    refine ⟨v (i+1)::s,by simp [k],⟨rfl,v (i+2),h i,g⟩,?_⟩
    unfold fee at *;rw [total];simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ];grind

theorem grow (h : Range r t) (p : Counter r t) :
    ∃ (A X Y B : Pt) (l : Nat) (xs : List Pt), Good r t A ∧ Good r t X ∧ Good r t Y ∧ Good r t B ∧
      xs≠[] ∧ Scan r t (liftPt r t A X) X xs Y (liftPt r t B Y) ∧
      xs.length=6*l+3 ∧ fee r t xs < -6*(t*(3*r-1)) := by
  have d0:=degree h
  obtain ⟨v,n,s,g,e⟩:=loops p (b:=12*(t*(3*r-1))+1) (by omega)
  obtain ⟨xs,k,f,u⟩:=slice s 1 (6*n+3)
  have ne : xs≠[] := by intro a;rw [a] at k;simp at k
  have a:=reLeft (enlarge (g 0) (s 0)) f ne
  have b:=reRight (enlarge (g _) (s (1+(6*n+3))).rev) a ne
  refine ⟨_,_,_,_,n,xs,g _,g _,g _,g _,ne,b,k,?_⟩
  rw [u,show 1+1=2 from rfl,HalfCore.join]
  have k0:=Int.mul_nonneg (show 0≤t by have :=h.ht;omega) (show 0≤r by have :=h.hr;omega)
  have p0:=(g (2+6*n)).2.1
  have p1:=(g (2+6*n+1)).2.1
  have p2:=(g (2+6*n+1+1)).2.1
  rw [Int.natCast_add,Int.mul_add]
  simp only [total,show ((3:Nat):Int)=3 by decide]
  omega
end E612.Ash
