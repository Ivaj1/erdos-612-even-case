import BankSmall
import BankSharp
namespace E612.Bank
open Bridge Harbor Link Hill Reef
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int} {i n k : Nat} {a u : Harbor.Seq}

variable {C D M N : Int}

theorem propagation (t : Road r upper A B C D M N) :
    26*M≥11*((C-D)-(A-B)) ∧ 2*M≥(C-D)-(A-B) := by
  induction t with
  | stop => omega
  | move j s t ih => have := speed s;omega

def problem (r A B L x y z R p q w M N : Int) : Prop :=
    Road r upper A B x L M N ∧ Window r L x y z R p q w ∧
    R≤z ∧ 0<x-L+z-R ∧
    (2*M-tag r A B < min (x-L) (max (27-p-q-w) (2*(27-p-q-w)-(z-R)))) ∧
    0≤N ∧ M≤14 ∧
    26*M≥11*((x-L)-(A-B)) ∧
    (r≤25 ∨ 25*(N+max 0 (27-p-q-w))>spare r) ∧
    (x+L≤10*r+1 ∨ (r≤25 ∧ N=0 ∧ 27≤p+q+w))

theorem peak (s : Window r L x y z R p q w) : 16≤p+q+w := by
  have := low s.toStep;have := s.hp;have := s.hw;omega

theorem restriction (hr : 16≤r) (b : 1≤B) (e : sector r A B)
    (t : Road r upper A B x L M N) (s : Window r L x y z R p q w)
    (g : R≤z) (c : 0<x-L+z-R) (f : ¬Bank.share (x-L) (z-R) (p+q+w-27) (2*M-tag r A B)) :
    problem r A B L x y z R p q w M N := by
  have nn := (ends t).2.2
  have j : r≤25 ∨ 25*(N+max 0 (27-p-q-w))>spare r := by
    by_cases u : r≤25
    · exact Or.inl u
    by_cases k : 25*(N+max 0 (27-p-q-w))≤spare r
    · exact False.elim (f (small (by omega) b t s g k))
    omega
  have d : x+L≤10*r+1 ∨ (r≤25 ∧ N=0 ∧ 27≤p+q+w) := by
    by_cases l : x+L≤10*r+1
    · exact Or.inl l
    by_cases n : 0<N
    · exact False.elim (f (far hr e t s g n (by omega)))
    by_cases a : p+q+w≤26
    · have := (size s.toStep a).1;unfold T at this;omega
    unfold Hill.spare at j;omega
  have := tagBound hr e
  have := peak s
  unfold Bank.share at f
  refine ⟨t,s,g,c,?_,nn,?_,(propagation t).1,j,d⟩
  all_goals clear d j; omega

open HalfCore
theorem witness (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) :
    ∃ A B L x y z R p q w M N, 1≤A ∧ 1≤B ∧ sector r A B ∧
       problem r A B L x y z R p q w M N := by
  apply Classical.byContradiction
  intro no
  have h : allSafe r := by
    intro A B a b e L x y z R p q w M N t s g c
    apply Classical.byContradiction
    intro f
    exact no ⟨A,B,L,x,y,z,R,p,q,w,M,N,a,b,e,restriction hr b e t s g c f⟩
  have := Bank.nine hr pos pa pu ha hu tr cc h
  omega
end E612.Bank
