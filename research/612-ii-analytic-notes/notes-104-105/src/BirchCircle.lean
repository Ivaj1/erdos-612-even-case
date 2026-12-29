import BirchCoin
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}

structure Pairs (r t : Int) (n : Nat) (v : Nat → Pt) : Prop where
  pos : 0<n
  pv : ∀ j, v (j+n)=v j
  at3 : ∀ j, Local r t (v j) (v (j+1)) (v (j+2))

structure Budget (r t : Int) (n : Nat) (v : Nat → Pt) (a : Seq) : Prop where
  pa : per n a
  nn : ∀ i, 0≤a i
  cap : ∀ i, (v i).a+a i≤2*(t*(3*r-1))

def cost (v : Nat → Pt) (a : Seq) (i : Nat) := (v i).a + a i
def allFunded (r : Int) (v : Nat → Pt) (a : Seq) :=
  ∀ i, funded r (v (i+1)) (v (i+2)) (v (i+3)) (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))

structure Added (r t : Int) (v : Nat → Pt) (a : Seq) (u : Nat → Pt) : Prop where
  up : ∀ i, Rise r t (v (i+1)) (u i)
  width : ∀ i, (u i).a=cost v a (i+1)
  qty : ∀ i, (u i).u=(v (i+1)).u+a i+a (i+1)+a (i+2)

theorem uniq (a : Good r t A) (b : Good r t B) (aa : A.a=B.a) (uu : A.u=B.u) :
    A=B := by
  have smaller {X Y : Pt} (a : Good r t X) (b : Good r t Y)
      (p : X.a=Y.a) (q : X.u=Y.u) : X.k≤Y.k := by
    by_cases h : Y.k<X.k
    · have := Int.mul_le_mul_of_nonneg_right (show Y.k≤X.k-1 by omega)
        (show 0≤X.u by have :=a.2.2.1;omega)
      rw [q] at this
      have e:=a.2.2.2.2.2.1;rw [q] at e
      have :=b.2.2.2.2.2.2;omega
    omega
  have z : A.k=B.k:=Int.le_antisymm (smaller a b aa uu) (smaller b a aa.symm uu.symm)
  cases A;cases B;simp_all

theorem build (h : Pairs r t n v) (g : Budget r t n v a) :
    ∃ u, Added r t v a u := by
  have q (i : Nat) : ∃ Y, Rise r t (v (i+1)) Y ∧ Y.a=cost v a (i+1) ∧
      Y.u=(v (i+1)).u+a i+a (i+1)+a (i+2) := by
    have :=g.nn i;have :=g.nn (i+1);have :=g.nn (i+2)
    have t₁:=(h.at3 i).gY
    unfold cost
    exact raisePoint t₁ (by omega) ⟨by have :=t₁.1;omega,g.cap _⟩ (by omega)
  exact ⟨fun i=>Classical.choose (q i),fun i=>(Classical.choose_spec (q i)).1,
    fun i=>(Classical.choose_spec (q i)).2.1,fun i=>(Classical.choose_spec (q i)).2.2⟩

theorem periodic (h : Pairs r t n v) (g : Budget r t n v a) (f : Added r t v a u) :
    ∀ j, u (j+n)=u j := by
  intro j
  apply uniq (f.up _).fresh (f.up _).fresh
  · rw [f.width,f.width];unfold cost
    rw [show j+n+1=j+1+n by omega,h.pv,g.pa]
  · rw [f.qty,f.qty,show j+n+1=j+1+n by omega,show j+n+2=j+2+n by omega,h.pv,g.pa,g.pa,g.pa]

theorem iffPaid (h : Pairs r t n v) (g : Budget r t n v a) (f : Added r t v a u) :
    line r t u ↔ allFunded r v a := by
  unfold line allFunded
  apply forall_congr'
  intro i
  have e: Grow r t (v (i+1)) (v (i+2)) (v (i+3)) (u i) (u (i+1)) (u (i+2))
      (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4)) :=
    ⟨h.at3 (i+1),f.up i,f.up (i+1),f.up (i+2),g.nn i,g.nn (i+4),
      f.width i,f.width (i+1),f.width (i+2),f.qty i,f.qty (i+1),f.qty (i+2)⟩
  exact exactRepair e
end E612.Birch
