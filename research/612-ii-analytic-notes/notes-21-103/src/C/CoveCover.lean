import CoveSort
namespace E612.Cove
open Bridge Hill Bank Shore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

inductive Cover (r : Int) (a b t : Series) : Nat → Nat → Nat → Prop where
| last {i j : Nat} (p : Piece r a b t i j) : Cover r a b t i j 1
| more {i j l k : Nat} (p : Piece r a b t i j) (v : Cover r a b t (j+1) l k) :
    Cover r a b t i l (k+1)

theorem split (hr : 16≤r) (s : Jetty.Core r n a b t) (g : band a b t i j)
    (lo : i≤j) (m : j<n) :
    ∃ k, Cover r a b t i j k ∧ k+mark r a b i≤1+mark r a b j := by
  suffices ∀ d i, j-i≤d → i≤j → band a b t i j →
      ∃ k, Cover r a b t i j k ∧ k+mark r a b i≤1+mark r a b j from
    this (j-i) i (by omega) lo g
  intro d
  induction d with
  | zero =>
    intro h dd l w
    have e : h=j := by omega
    subst h
    exact ⟨1,.last (one hr s w l m rfl),by omega⟩
  | succ d ih =>
    intro h dd l w
    have :=(movement s.line w l m).2.2
    by_cases u : mark r a b h=mark r a b j
    · exact ⟨1,.last (one hr s w l m u),by omega⟩
    let P:=fun z => h≤z ∧ mark r a b h<mark r a b z
    obtain ⟨z,⟨h1,h2⟩,f⟩:=Shore.short P (n:=j) ⟨l,by omega⟩
    have e0 : z≤j := by
      by_cases y : j<z
      · exact False.elim (f j y ⟨l,by omega⟩)
      omega
    have h0 : h<z := by
      by_cases y : h=z
      · subst h;omega
      omega
    have g1 : band a b t h (z-1) := fun k l b=>w k l (by omega)
    have b1 := (movement s.line g1 (by omega) (by omega)).2.2
    have z0 : mark r a b h=mark r a b (z-1) := by
      by_cases y : mark r a b h<mark r a b (z-1)
      · exact False.elim (f (z-1) (by omega) ⟨by omega,y⟩)
      omega
    have p:=one hr s g1 (by omega) (by omega) z0
    obtain ⟨k,c,v⟩:=ih z (by omega) e0 (fun k l b=>w k (by omega) b)
    refine ⟨k+1,.more p ?_,by omega⟩
    rwa [show z-1+1=z by omega]

theorem compress (hr : 16≤r) (s : Jetty.Core r n a b t)
    (p : 0<i) (lo : i≤j) (m : j+1<n)
    (h : ∀ k, i-1≤k → k≤j+1 → 14≤t k) :
    ∃ k, k≤2082 ∧ Cover r a b t i j k := by
  have g : band a b t i j := fun k a0 b0 => angles hr s (by omega) (by omega)
      (h (k-1) (by omega) (by omega)) (h k (by omega) (by omega)) (h (k+1) (by omega) (by omega))
  obtain ⟨k,p,c⟩:=split hr s g lo (by omega)
  have : mark r a b j≤2081 := cap _ _ _
  exact ⟨k,by omega,p⟩
end E612.Cove
