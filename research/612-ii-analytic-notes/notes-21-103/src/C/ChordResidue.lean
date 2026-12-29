import ChordRows
namespace E612.Chords
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}
variable {e : Args} {K : Int} {L U : Aff}

theorem evenLink (d a m P : Int) (hp : 2≤P) (ap : P=3*a) :
    ∃ h k : Int, a≤h ∧ h≤a+P-2 ∧ d+1-3*h-2*m=(P-1)*k := by
  let W:=P-1
  let b:=d+1-3*a-2*m
  have w : 0<W := by unfold W;omega
  have z := Int.emod_nonneg (a*b) (by omega : W≠0)
  have u := Int.emod_lt_of_pos (a*b) w
  have y := Int.emod_add_mul_ediv (a*b) W
  refine ⟨a+(a*b)%W,3*(a*b/W)-b,by omega,by unfold W at *;omega,?_⟩
  have c : b-3*((a*b)%W)=W*(3*(a*b/W)-b) := by
    have i : W=3*a-1 := by unfold W;omega
    grind
  unfold W b at *;omega
theorem oddLink (d m P : Int) (hp : 2≤P) :
    ∃ h k : Int, 1≤h ∧ h≤P-1 ∧ d+1-3*h-2*(m-P*h)=(P-1)*k := by
  let W:=P-1
  let b:=d-2*m
  have w : 0<W := by unfold W;omega
  have z := Int.emod_nonneg b (by omega : W≠0)
  have u := Int.emod_lt_of_pos b w
  have y := Int.emod_add_mul_ediv b W
  refine ⟨1+b%W,b/W+2*(1+b%W),by omega,by unfold W at *;omega,?_⟩
  have i : W=P-1 := rfl
  have j : b=d-2*m := rfl
  grind

theorem even {t P : Aff} {us : List Block}
    (hr : 500≤r) (hs : 0≤s) (hk : s≤K) (k0 : 0<K)
    (ht : 1≤atS s t) (hp : 2≤atS s P) (ap : atS s P=3*atS s L)
    (eq : atS s U=atS s L+atS s P-2) (ne : us≠[])
    (test : (duties t P (us.map make)).all (good l K L U)=true) :
    Counter r (atS s t) := by
  let c:=rounds r l
  obtain ⟨h,k,v,u,z⟩ := evenLink (atS s t*(3*r-1)) (atS s L)
    (atE ⟨r,s,0,c⟩ (D (us.map make))) (atS s P) hp ap
  have reg : Region ⟨r,s,h,c⟩ l K L U := ⟨hr,hs,hk,k0,v,by rw [eq];exact u,rfl⟩
  apply finish (k:=k) (t:=t) (P:=P) hr ht hp (by simpa using ne) (implies reg test)
  rw [A,eSub,eSub,eAdd,atDegree,eLit,eTimes,eTimes,affConst,affConst,eH,stable us]
  exact z

theorem odd {t P : Aff} {us : List Block}
    (hr : 500≤r) (hs : 0≤s) (hk : s≤K) (k0 : 0<K)
    (ht : 1≤atS s t) (hp : 2≤atS s P) (low : atS s L=1)
    (eq : atS s U=atS s P-1)
    (test : (duties t P (lead P::us.map make)).all (good l K L U)=true) :
    Counter r (atS s t) := by
  let c:=rounds r l
  obtain ⟨h,k,v,u,z⟩ := oddLink (atS s t*(3*r-1))
    (atE ⟨r,s,0,c⟩ (D (lead P::us.map make))) (atS s P) hp
  have reg : Region ⟨r,s,h,c⟩ l K L U := ⟨hr,hs,hk,k0,by rw [low];exact v,by rw [eq];exact u,rfl⟩
  apply finish (k:=k) (t:=t) (P:=P) hr ht hp (by simp) (implies reg test)
  rw [A,eSub,eSub,eAdd,atDegree,eLit,eTimes,eTimes,affConst,affConst,eH,falling P]
  exact z
end E612.Chords
