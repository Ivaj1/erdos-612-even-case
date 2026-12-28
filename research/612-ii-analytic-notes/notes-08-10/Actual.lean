import Packet
namespace E612.Spine
open Seams Ledger Mixed Charges
open scoped Classical
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r : Int} {a u : Ledger.Seq} {i j k n l : Nat}


noncomputable def claim (r : Int) (a u : Ledger.Seq) (i : Nat) :=
  left r a u i+near r a u i+Ledger.far r a u i+right r a u i
noncomputable def lower (r : Int) (a u : Ledger.Seq) (i : Nat) : Rat :=
  if mark r a i then
    if mark r a (i+3) then Charges.rate r*(12*(cost r (u (i+1)) (u (i+2)) (u (i+3)):Rat))
    else Charges.rate r*(reserve r (a i) (a (i+1)):Rat)
  else if mark r a (i+3) then Charges.rate r*(reserve r (a (i+4)) (a (i+3)):Rat) else 0

theorem bottom (s : Word r a u) (n : Nat) : lower r a u n≤claim r a u n := by
  have t := s.triple n
  have b := s.triple (n+1)
  have c := s.triple (n+2)
  have j := pair s n
  have k := pair s (n+1)
  have j' : u (n+1)*a (n+2)+u (n+2)*a (n+1)≤2*r*u (n+2)*u (n+1) := by grind
  have k' : u (n+2)*a (n+3)+u (n+3)*a (n+2)≤2*r*u (n+3)*u (n+2) := by grind
  have e1 := mass t s.hr (s.hu n)
  have e2 := mass b s.hr (s.hu (n+1))
  have e3 := mass c s.hr (s.hu (n+2))
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c e2 e3 k
  by_cases l : mark r a n
  · by_cases f : mark r a (n+3)
    · have x := congrArg (fun k:Int => (k:Rat)*eps r) b
      have y := congrArg (fun k:Rat => k*eps r) x
      have z := (scaling s.hr).2.1
      have w := congrArg (fun t:Rat => t*((u (n+1):Rat)+u (n+2)+u (n+3)-27)) z
      have h := congrArg (fun t:Rat => t*eps r) w
      have eq : Charges.rate r*(12*(cost r (u (n+1)) (u (n+2)) (u (n+3)):Rat))=
          U r (a (n+1)) (u (n+1))+U r (a (n+2)) (u (n+2))+U r (a (n+3)) (u (n+3)) := by
        unfold U X Charges.rate cost;grind
      simp only [claim,lower,left,right,near,Ledger.far,ite_eq_left l,ite_eq_left f,E,edge]
      grind
    have u0 : Endpoint.Window r (a (n+4)) (a (n+3)) (a (n+2)) (a (n+1)) (a n)
        (u (n+3)) (u (n+2)) (u (n+1)) := by
      refine ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu (n+2),s.hu (n+1),s.hu n,
        by omega,by omega,by omega,k',by grind,?_,?_⟩
      all_goals unfold mark lit at l f; simp only [Nat.add_assoc,Nat.reduceAdd] at f; omega
    have v := spare u0
    simp only [claim,lower,left,right,near,Ledger.far,ite_eq_left l,ite_eq_right f,E,edge]
    unfold single edge at v
    grind
  by_cases f : mark r a (n+3)
  · have u0 : Endpoint.Window r (a n) (a (n+1)) (a (n+2)) (a (n+3)) (a (n+4))
        (u (n+1)) (u (n+2)) (u (n+3)) :=
      ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu n,s.hu (n+1),s.hu (n+2),
        b,by omega,by omega,j,by grind,f,l⟩
    have v := spare u0
    simp only [claim,lower,left,right,near,Ledger.far,ite_eq_right l,ite_eq_left f,E,edge]
    unfold single edge at v
    grind
  simp only [claim,lower,left,right,near,Ledger.far,ite_eq_right l,ite_eq_right f]
  grind


open Cycle
theorem account (s : Word r a u) (d : Period n a) (c : Period n u) :
    Period n (claim r a u) ∧ sum n (claim r a u)≤sum n (Ledger.E r a u) := by
  have d' (i k : Nat) : a (i+n+k)=a (i+k) := by rw [show i+n+k=i+k+n by omega,d]
  have c' (i k : Nat) : u (i+n+k)=u (i+k) := by rw [show i+n+k=i+k+n by omega,c]
  have m : Period n (mark r a) := by intro i; unfold mark; rw [d',d]
  have m' (i k : Nat) : mark r a (i+n+k)=mark r a (i+k) := by rw [show i+n+k=i+k+n by omega,m]
  have ep : Period n (E r a u) := by intro i; unfold E; rw [d',c',d',c']
  have ep' (i k : Nat) : E r a u (i+n+k)=E r a u (i+k) := by rw [show i+n+k=i+k+n by omega,ep]
  have lp : Period n (left r a u) := by
    intro i; unfold left; simp only [d',c',d i]; have := m i; grind
  have np : Period n (near r a u) := by intro i; unfold near; simp only [ep i]; have := m i; have := m' i 3; grind
  have fp : Period n (Ledger.far r a u) := by intro i; unfold Ledger.far; simp only [ep']; have := m i; have := m' i 3; grind
  have rp : Period n (right r a u) := by intro i; unfold right; simp only [d',c'];have := m' i 3;grind
  have payAll : sum n (claim r a u)=sum n (left r a u)+sum n (near r a u)+sum n (Ledger.far r a u)+sum n (right r a u) := by unfold claim; rw [add,add,add]
  have useAll := le n (cover s)
  rw [add,add,add,rotate lp 3,rotate np 2,rotate fp 1,rotate ep 2] at useAll
  refine ⟨?_,by grind⟩
  intro i;unfold claim;rw [lp,np,fp,rp]

theorem badSum (s : Word r a u) (d : Period n a) (c : Period n u)
    (bad : sum n (widths a)<(n:Rat)*9*r) : sum n (claim r a u)<0 := by
  have h0 := (account s d c).2
  rw [halves s d c,identity s d] at h0
  obtain ⟨e,k,_⟩ := scaling s.hr
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr s.hr) (Rat.le_of_lt e)
  have p := Rat.mul_pos (show 0<2*(1+eps r) by grind) (show 0<3-eps r by grind)
  have := Rat.mul_pos p (show 0<(n:Rat)*9*r-sum n (widths a) by grind)
  grind
end E612.Spine
