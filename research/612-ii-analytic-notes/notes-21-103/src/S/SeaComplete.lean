import SeaBill
namespace E612.Sea
open Bank
open Bridge Harbor Link Hill Reef
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int} {i n k : Nat} {a u : Harbor.Seq}

variable {C D M N I J K W : Int}

theorem shield (hr : 16≤r) (t : Road r everywhere A B C D M N) (f : secured r A B) :
    Road r Bank.upper A B C D M N ∨ C-D≤2*M-tag r A B := by
  by_cases l : A<B
  · have := coast t;have := easy hr (Int.le_of_lt l);right;omega
  rcases splitRoad t (by omega) with h|⟨L,x,y,z,R,p,q,w,I,J,K,W,u,s,h,v,e,_⟩
  · exact Or.inl h
  have a : L≤x := (ends u).2.1
  have := speed s
  have b := once s (by omega) a (by omega) (f _ _ _ _ _ _ _ _ _ _ u s (by omega))
  have := coast v;right;omega

theorem mixedPay (hr : 16≤r) (t : Road r everywhere A B C D M N)
    (f : secured r A B) (g : secured r D C) :
    Road r Bank.upper A B C D M N ∨ Road r Bank.upper D C B A M N ∨
    tag r A B+tag r D C≤2*M := by
  by_cases l : A<B
  · have u := mirror (Q:=everywhere) t (fun _ _ _ => trivial)
    rcases shield hr u g with h|h
    · exact Or.inr (Or.inl h)
    have := easy hr (Int.le_of_lt l)
    exact Or.inr (Or.inr (by omega))
  rcases splitRoad t (by omega) with h|⟨L,x,y,z,R,p,q,w,I,J,K,W,u,s,h,v,e,_⟩
  · exact Or.inl h
  right;right
  have a : L≤x := (ends u).2.1
  have b := f _ _ _ _ _ _ _ _ _ _ u s (by omega)
  rcases shield hr (mirror (Q:=everywhere) v (fun _ _ _ => trivial)) g with h'|h'
  · have c := g _ _ _ _ _ _ _ _ _ _ h' (invert s) a
    rw [show w+q+p-27=p+q+w-27 by omega] at c
    have := speed s
    have := twicePaid s (by omega) a (by omega) b c
    omega
  have := speed s
  have := once s (by omega) a (by omega) b
  omega

theorem account (s : Word 9 r a u) (cc : HalfCore.Checks r a u) (b : chooseMark r a i)
    (v : segment (chooseMark r a) i k)
    (f : secured r (a (i+1)) (a i)) (g : secured r (a (i+3*k)) (a (i+3*k+1))) :
    enter r a i+leave r a (i+3*k)≤2*net u i k := by
  by_cases d : Debt r a u i k
  · obtain ⟨_,h,l⟩ := tight s b v d
    have z : 0<loss u i k := by
      by_cases q : 25*loss u i k≤quota r
      · have := cover s b v q;have := unrounded s d;grind
      unfold quota at q;omega
    have t := path s cc v (P:=everywhere) (fun _ _ => trivial)
    rcases mixedPay s.hr t f g with r1|r2|r3
    · have := finish s.hr (s.ha _) (s.ha _) r1 z
      unfold Beam.fundOut delta at l;grind
    · have := finish s.hr (s.ha _) (s.ha _) r2 z
      unfold Beam.fundIn delta at h;grind
    exact r3
  unfold Debt at d;omega

def allEntries (r : Int) := ∀ A B, 1≤A → 1≤B → sector r A B → entry r A B

open HalfCore

theorem criterion (hr : 26≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (ok : allEntries r) : r*9*n≤HalfCore.total a 0 n := by
  have hl : 16≤r := by omega
  have w := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have s : Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),hl,ha,fun _ => hu _,fun i => by have := tr i;omega,w.pair⟩
  apply Reef.nine hl pos pa pu ha hu tr cc
  intro i k hn v b h e
  have x := reached h b
  apply account s cc b h (descend hr (ha _) (ok _ _ (ha _) (ha _) b))
  apply descend hr (ha _)
  apply ok _ _ (ha _) (ha _)
  unfold chooseMark sector at x;unfold sector;omega
end E612.Sea
