import ShoreTrail
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

open Reef

def fails (r A B x L M : Int) := ∃ y z R p q w,
  Window r L x y z R p q w ∧ R≤z ∧ 0<x-L+z-R ∧
  ¬Bank.share (x-L) (z-R) (p+q+w-27) (2*M-tag r A B)

structure Loss (r : Int) (n : Nat) (a b t : Series) : Prop where
  line : Trail r n a b t
  bad : fails r (a 0) (b 0) (a n) (b n) (mass a b t n)

def minimal (r : Int) (n : Nat) :=
  ∀ k, k<n → ∀ a b t, ¬Loss r k a b t

theorem short (P : Nat → Prop) (a : P n) : ∃ j, P j ∧ ∀ k, k<j → ¬P k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases g : ∃ k, k<n ∧ P k
    · obtain ⟨k,c,h⟩ := g
      exact ih k c h
    exact ⟨n,a,fun k e f => g ⟨k,e,f⟩⟩

theorem choose (h : Loss r n a b t) :
    ∃ k u v f, Loss r k u v f ∧ minimal r k := by
  obtain ⟨k,⟨u,v,f,s⟩,g⟩:=short (fun i => ∃ u v f, Loss r i u v f) (n:=n) ⟨a,b,t,h⟩
  exact ⟨k,u,v,f,s,fun j e l m p z => g j e ⟨l,m,p,z⟩⟩

theorem shortfall (s : Loss r n a b t) (h : k≤n) :
    2*mass a b t k-tag r (a 0) (b 0)+4*((n:Int)-k)<a k-b k := by
  obtain ⟨y,z,R,p,q,w,v,e,c,f⟩:=s.bad
  have := Shore.past s.line h
  unfold Bank.share at f;omega

theorem strict (hr : 16≤r) (s : Loss r n a b t) (w : minimal r n) :
    ∀ k, k≤n → b k<a k := by
  intro k h
  induction k with
  | zero =>
    by_cases e : a 0≤b 0
    · have := Bank.easy hr e
      have z := shortfall s h
      have : mass a b t 0=0 := by unfold mass;rw [HalfCore.total];omega
      omega
    omega
  | succ k ih =>
    have l := ih (by omega)
    have u := s.line.go k (by omega)
    have b0 := (s.line.on (k+1) h).2.1
    by_cases e : a (k+1)=b (k+1)
    · have z := shortfall s h
      rw [extra] at z
      apply False.elim
      apply w k (by omega) a b t
      refine ⟨trim s.line (by omega),⟨_,_,_,_,_,_,u,by omega,by omega,?_⟩⟩
      have := speed u
      unfold Bank.share;omega
    omega

theorem length (hr : 16≤r) (s : Loss r n a b t) :
    4*(n:Int)<a 0-b 0+7 ∧ 8*(n:Int)<27*r+2 := by
  have h:=s.line.on 0 (by omega)
  have :=tagBound hr h.2.2
  have z:=shortfall s (by omega : 0≤n)
  have : mass a b t 0=0 := by unfold mass;rw [HalfCore.total];omega
  unfold sector at h;omega
end E612.Shore
