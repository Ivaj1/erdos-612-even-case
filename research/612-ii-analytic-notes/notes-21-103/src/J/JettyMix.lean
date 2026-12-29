import JettyLift
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

open Harbor Link
variable {u : Series}

theorem mixed (hr : 16≤r) (t : Track r everywhere A B C D M N)
    (f : safe r A B) (g : safe r D C) :
    Road r upper A B C D M N ∨ Road r upper D C B A M N ∨
    tag r A B+tag r D C≤2*M := by
  by_cases l : A<B
  · have u := mirror (Q:=everywhere) t (fun _ _ _ => trivial)
    rcases barrierUp hr u g with h|h
    · exact Or.inr (Or.inl h)
    have := easy hr (Int.le_of_lt l)
    exact Or.inr (Or.inr (by omega))
  rcases splitRoad t (by omega) with h|⟨L,x,y,z,R,p,q,w,I,J,K,W,u,ql,s,h,v,e,_⟩
  · exact Or.inl h
  right;right
  have a : L≤x := (Bank.ends u).2.1
  have b := f _ _ _ _ _ _ _ _ _ _ u ql s (by omega) (by omega)
  rcases barrierUp hr (mirror (Q:=everywhere) v (fun _ _ _ => trivial)) g with h'|h'
  · have c := g _ _ _ _ _ _ _ _ _ _ h' ql (invert s) a (by omega)
    rw [show w+q+p-27=p+q+w-27 by omega] at c
    have := speed s
    have := double (by omega) (by omega) (by omega) b c
    omega
  have := speed s
  have := single (by omega) (by omega) (by omega) (by omega) b
  omega

theorem balance (s : Word 9 r a u) (cc : HalfCore.Checks r a u) (b : chooseMark r a i)
    (v : segment (chooseMark r a) i k)
    (f : safe r (a (i+1)) (a i)) (g : safe r (a (i+3*k)) (a (i+3*k+1))) :
    enter r a i+leave r a (i+3*k)≤2*net u i k := by
  by_cases d : Debt r a u i k
  · obtain ⟨_,h,l⟩ := tight s b v d
    have z : 0<loss u i k := by
      by_cases q : 25*loss u i k≤quota r
      · have := cover s b v q;have := unrounded s d;grind
      unfold quota at q;omega
    have t := path s cc v (P:=everywhere) (fun _ _ => trivial)
    rcases mixed s.hr (compress always t) f g with r1|r2|r3
    · have := finish s.hr (s.ha _) (s.ha _) r1 z
      unfold Beam.fundOut delta at l;grind
    · have := finish s.hr (s.ha _) (s.ha _) r2 z
      unfold Beam.fundIn delta at h;grind
    exact r3
  unfold Debt at d;omega

def allSafe (r : Int) := ∀ A B, 1≤A → 1≤B → sector r A B → safe r A B

open HalfCore

theorem nine (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (ok : allSafe r) : r*9*n≤HalfCore.total a 0 n := by
  have w := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have s : Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),hr,ha,fun _ => hu _,fun i => by have := tr i;omega,w.pair⟩
  apply Reef.nine hr pos pa pu ha hu tr cc
  intro i k hn v b h e
  have x := reached h b
  apply balance s cc b h (ok _ _ (ha _) (ha _) b)
  apply ok _ _ (ha _) (ha _)
  unfold chooseMark sector at x;unfold sector;omega
end E612.Jetty
