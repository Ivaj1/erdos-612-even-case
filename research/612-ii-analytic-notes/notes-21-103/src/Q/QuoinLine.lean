import QuoinEnvelope
namespace E612.Quoin
open Large HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}

def line (r t : Int) (v : Nat → Pt) := ∀ j, Check r t (v j) (v (j+1)) (v (j+2))

theorem fromWord (p : Counter r t) (h : 0<b) :
    ∃ (v : Nat → Pt) (n : Nat), line r t v ∧ (∀ j, Good r t (v j)) ∧
    total (fun j=>(v j).a) 2 n-t*r*(n:Int)≤ -b := by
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
  change total a 2 (n*b.toNat)-t*r*((n*b.toNat:Nat):Int)≤ -b
  rw [HalfCore.laps ha,Int.natCast_mul,Int.toNat_of_nonneg (by omega)]
  have :=Int.mul_le_mul_of_nonneg_right (show total a 0 n+1≤t*r*n by omega) (show 0≤b by omega)
  grind

theorem strip {v : Nat → Pt} (h : line r t v) (i n : Nat) :
    ∃ s, Scan r t (v i) (v (i+1)) s (v (i+n)) (v (i+n+1)) ∧
      fee r t s=total (fun j=>(v j).a) (i+1) n-t*r*(n:Int) := by
  induction n generalizing i with
  | zero => exact ⟨[],⟨rfl,rfl⟩,by simp [total,fee]⟩
  | succ n ih =>
    obtain ⟨s,g,f⟩:=ih (i+1)
    rw [show i+1+n=i+(n+1) by omega] at g
    refine ⟨v (i+1)::s,⟨rfl,v (i+2),h i,g⟩,?_⟩
    unfold fee at *;rw [total];simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ];grind
end E612.Quoin
