import ShoreCap
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

open Reef

def slide (a : Series) (i : Nat) : Series := fun j => a (i+j)
theorem slideTotal (t : Series) (i k n : Nat) :
    HalfCore.total (slide t i) k n=HalfCore.total t (i+k) n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [HalfCore.total,HalfCore.total,ih];rfl

theorem slideMass (a b t : Series) (i n : Nat) :
    mass a b t (i+n)=mass a b t i+mass (slide a i) (slide b i) (slide t i) n := by
  unfold mass;rw [HalfCore.join,slideTotal];unfold slide;simp only [Nat.zero_add,Nat.add_zero];omega

theorem slideTrail (s : Trail r (k+n) a b t) :
    Trail r n (slide a k) (slide b k) (slide t k) :=
  ⟨fun j h=>s.on (k+j) (by omega),fun j h=>s.go (k+j) (by omega)⟩

theorem suffix (s : Loss r n a b t) (e : minimal r n) (l : 0<k) (u : k≤n) :
    2*mass a b t k+tag r (a k) (b k)<tag r (a 0) (b 0) := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le u
  by_cases z : tag r (a 0) (b 0)≤2*mass a b t k+tag r (a k) (b k)
  · obtain ⟨y,z1,R,p,q,w,v,h,c,f⟩:=s.bad
    have b0:=slideMass a b t k n
    apply False.elim
    apply e n (by omega) (slide a k) (slide b k) (slide t k)
    refine ⟨slideTrail s.line,⟨y,z1,R,p,q,w,v,h,c,?_⟩⟩
    unfold Bank.share at *
    unfold slide at *
    simp only [Nat.add_zero] at *
    omega
  omega

theorem boundsOn (hr : 16≤r) (s : Loss r n a b t) (e : minimal r n) :
    1≤n ∧ 4*(n:Int)<a 0-b 0+7 ∧ 8*(n:Int)<27*r+2 ∧
    ∀ k, k≤n → b k<a k ∧
      2*mass a b t k-Reef.tag r (a 0) (b 0)+4*((n:Int)-k)<a k-b k ∧
      (0<k → 2*mass a b t k+Reef.tag r (a k) (b k)<Reef.tag r (a 0) (b 0)) := by
  have u:=length hr s
  refine ⟨?_,u.1,u.2,fun k h => ⟨strict hr s e k h,shortfall s h,fun hp => suffix s e hp h⟩⟩
  by_cases h : n=0
  · subst n
    have sb:=s.bad
    rw [show mass a b t 0=0 by unfold mass;rw [HalfCore.total];omega] at sb
    exact False.elim (start hr (s.line.on 0 (by omega)).2.2 sb)
  omega
end E612.Shore
