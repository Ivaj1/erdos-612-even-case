import SlateReach
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

open HalfCore (Seq total per)

def line (v : Nat → Pt) := ∀ j, Check 12 10 (v j) (v (j+1)) (v (j+2))

theorem fromWord (p : Counter 12 10) :
    ∃ (v : Nat → Pt) (n : Nat), 0<n ∧ line v ∧ (∀ j, Good 12 10 (v j)) ∧
    total (fun j=>(v j).a) 2 n-120*(n:Int)≤ -2500 := by
  obtain ⟨n,a,u,k,ha,hu,size,pos,g,t,m⟩:=p
  have f (i : Nat) : ∃ c, HalfCore.Contact 12 (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) c := t i
  let c (i : Nat) := Classical.choose (f i)
  have hc (i : Nat) : HalfCore.Contact 12 (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) (c i) := Classical.choose_spec (f i)
  let v (i : Nat) : Pt := ⟨a i,u i,c (i+n-1)⟩
  have good (j : Nat) : Good 12 10 (v j) := by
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
  have w : line v := by
    intro i
    refine ⟨good _,g i,?_⟩
    have e:=hc (i+n)
    rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,ha,ha,ha,hu,hu,hu] at e
    simp only [Large.tax,v,show i+1+n-1=i+n by omega]
    exact e.2.2.2
  refine ⟨v,n*2500,by omega,w,good,?_⟩
  change total a 2 (n*2500)-120*((n*2500:Nat):Int)≤ -2500
  rw [HalfCore.laps ha,Int.natCast_mul];omega

theorem strip {v : Nat → Pt} (h : line v) (i n : Nat) :
    ∃ s, Scan 12 10 (v i) (v (i+1)) s (v (i+n)) (v (i+n+1)) ∧
      fee s=total (fun j=>(v j).a) (i+1) n-120*(n:Int) := by
  induction n generalizing i with
  | zero => exact ⟨[],⟨rfl,rfl⟩,by simp [total,fee]⟩
  | succ n ih =>
    obtain ⟨s,g,f⟩:=ih (i+1)
    rw [show i+1+n=i+(n+1) by omega] at g
    refine ⟨v (i+1)::s,⟨rfl,v (i+2),h i,g⟩,?_⟩
    unfold fee at *;rw [total];simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ];omega
end E612.Slate
