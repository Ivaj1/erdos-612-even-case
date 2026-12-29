import CoveGlue
namespace E612.Cove
open Bridge Hill Bank Shore
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

theorem allHigh (hr : 16≤r) (s : Jetty.Core r n a b t)
    (lo : i≤j) (m : j<n)
    (h : ∀ k, i≤k → k≤j → 14≤t k) :
    changeRun r a b t i j 220694 := by
  by_cases eq : i=j
  · subst j
    refine ⟨by omega,[mode a b t i],?_,by rw [blocks];omega,unit s.line m⟩
    rw [show i+1-i=1 by omega];simp [row]
  let x:=mode a b t i
  let z:=mode a b t j
  have r0 : blocks [x]=1 := by rw [blocks]
  have r1 : blocks [z]=1 := by rw [blocks]
  by_cases eq1 : i+1=j
  · subst j
    refine ⟨lo,[x]++[z],?_,?_,put (unit s.line (by omega)) (unit s.line m)⟩
    · rw [show i+1+1-i=2 by omega];simp [row,x,z]
    have :=costs [x] [z];omega
  have e:=assembled hr s (i:=i+1) (j:=j-1) (by omega) (by omega) (by omega)
     (fun k l f=>h k (by omega) (by omega))
  obtain ⟨_,u,p,bc,f⟩:=e
  rw [show j-1+1=j by omega] at f p
  refine ⟨lo,([x]++u)++[z],?_,?_,put (put (unit s.line (by omega)) f) (unit s.line m)⟩
  · rw [show j+1-i=1+(j-(i+1)+1) by omega,rowJoin,rowJoin a b t (i+1) (j-(i+1)) 1,
       show i+1+(j-(i+1))=j by omega,List.append_assoc]
    exact List.Perm.append (List.Perm.refl _) (List.Perm.append p (List.Perm.refl _))
  have :=costs ([x]++u) [z];have :=costs [x] u;omega

open HalfCore
theorem witness (hr : 16≤r) (pos : 0<n) (pa : per n a) {u : Series} (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) :
    ∃ k x y t, Jetty.Core r k x y t ∧
      (∃ Z C R p q w N, 7≤q ∧ q<118 ∧ problem r (x 0) (y 0) (y k) (x k) Z C R p q w (mass x y t k) N) ∧
      (∀ i, i<k → 7≤t i ∧ t i<118) ∧
      (∀ i j, i<j → j≤k → (x i≠x j ∨ y i≠y j) ∧ Jetty.ruleOn x y t i j) ∧
      (∀ i j, i≤j → j<k → (∀ l, i≤l → l≤j → 14≤t l) → changeRun r x y t i j 220694) := by
  obtain ⟨k,x,y,t,s,c,z,w⟩:=Jetty.witness hr pos pa pu ha hu tr cc bad
  exact ⟨k,x,y,t,s,c,z,w,fun _ _ => allHigh hr s⟩
end E612.Cove
