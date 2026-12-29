import JuniperZero
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
variable {N : Threshold}

def rule (r t q x y : Int) :=
  q≤y ∧ y≤x ∧ x≤t*(3*r-1)-1 ∧ 1≤q ∧ x≤(2*r-1)*q ∧
  t*(3*r-1)+q-1-y≤(2*r-1)*q ∧
  (t*(3*r-1)+q-1-y≤r*q ∨ t*(3*r-1)+q-1≤2*r*q)

theorem run (H : Range r t) (T : Half r t 0 W N) (f : rule r t q x y)
    (v : 0≤n) (o : x-(q-1)*n=y-(q-1)) :
    point r t x W-point r t (y-(q-1)) W≤n*(q-t) := by
  have : ∀ j : Nat, ∀ z, rule r t q z y → z-(q-1)*(j:Int)=y-(q-1) →
      point r t z W-point r t (y-(q-1)) W≤(j:Int)*(q-t) := by
    intro j
    induction j with
    | zero =>
      intro z _ e
      simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at e
      rw [e];simp
    | succ j ih =>
      intro z l e
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one] at e
      have eq:=unit H T (x:=z) (q:=q) (by unfold rule at l;omega)
        l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 (by unfold rule at l;omega) (by unfold rule at l;omega)
      by_cases k : j=0
      · subst j;simp only [Int.natCast_zero,Int.mul_zero,Int.natCast_succ,Int.zero_add,Int.one_mul] at *
        rw [show z-(q-1)=y-(q-1) by omega] at eq;exact eq
      have g:=Int.mul_le_mul_of_nonneg_left (show 1≤(j:Int) by omega)
        (show 0≤q-1 by unfold rule at l;omega)
      rw [Int.mul_one] at g
      have a:=ih (z-(q-1)) (by unfold rule at *;omega) (by omega)
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul];omega
  rw [←Int.toNat_of_nonneg v] at o ⊢
  exact this n.toNat x f o

theorem series (H : Range r t) (T : Half r t 0 W N) (n0 : 1≤n)
    (d : x-(q-1)*n=z) (g : rule r t q x (z+(q-1))) :
    point r t x W-point r t z W≤n*(q-t) := by
  have e:=run H T g (n:=n) (by omega) (by omega)
  rw [show z+(q-1)-(q-1)=z by omega] at e;exact e

theorem descend (x y b : Int) (h : y<x) (k : 1≤b) :
    ∃ z n, 1≤n ∧ x-b*n=z ∧ y-b<z ∧ z≤y := by
  refine ⟨x-b*((x-y-1)/b+1),(x-y-1)/b+1,?_,rfl,?_⟩
  · have :=Int.ediv_nonneg (show 0≤x-y-1 by omega) (show 0≤b by omega);omega
  have :=Int.emod_add_ediv_mul (x-y-1) b
  have :=Int.emod_nonneg (x-y-1) (show b≠0 by omega)
  have :=Int.emod_lt_of_pos (x-y-1) k
  rw [Int.mul_add,Int.mul_one,Int.mul_comm b];omega

theorem boundCount {a b c d e f g i j x y z w u v k l m : Int}
    (s : 22≤r)
    (p0 : 27*r-10-13*a=x) (v0 : 26*r-26<x)
    (p1 : x-12*b=y) (v1 : 24*r-24<y)
    (p2 : y-11*c=z) (v2 : 22*r-22<z)
    (p3 : z-10*d=w) (v3 : 20*r-20<w)
    (p4 : w-9*e=u) (v4 : u≤17*r-1)
    (p5 : u-10*f=v) (v5 : v≤16*r)
    (p6 : v-11*g=k) (v6 : k≤15*r+1)
    (p7 : k-12*i=l) (v7 : l≤14*r+2)
    (p8 : l-13*j=m) (v8 : m≤13) :
    18*r-10<8*(a+b+c+d+e+f+g+i+j) := by
  omega
end E612.Juniper
