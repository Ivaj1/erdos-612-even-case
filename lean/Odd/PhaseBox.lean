import Odd.Contacts

/-! An integer shift per residue class. If infeasible, one comparison in
a class or a sum of three extremal bounds certifies infeasibility. -/
namespace E612.Odd.Phase
open Scalar
variable {lo hi f : ℕ → ℤ} {D : ℤ}

def Box (lo hi : ℕ → ℤ) (D : ℤ) :=
  (∀ i j, i%3=j%3 → lo i ≤ hi j) ∧
  (∀ i j k, i%3=0 → j%3=1 → k%3=2 →
    lo i+lo j+lo k ≤ D ∧ D ≤ hi i+hi j+hi k)

theorem extrema (h : Box lo hi D) (r : ℕ) :
    ∃ a b, a%3=r%3 ∧ b%3=r%3 ∧ lo a ≤ hi b ∧
      ∀ i, i%3=r%3 → lo i ≤ lo a ∧ hi b ≤ hi i := by
  obtain ⟨_,⟨a,ha,rfl⟩,ma⟩ := Int.exists_greatest_of_bdd
    (P:=fun x => ∃ i, i%3=r%3 ∧ lo i=x)
    ⟨hi r,by rintro _ ⟨i,e,rfl⟩; exact h.1 i r e⟩ ⟨lo r,r,rfl,rfl⟩
  obtain ⟨_,⟨b,hb,rfl⟩,mb⟩ := Int.exists_least_of_bdd
    (P:=fun x => ∃ i, i%3=r%3 ∧ hi i=x)
    ⟨lo r,by rintro _ ⟨i,e,rfl⟩; exact h.1 r i e.symm⟩ ⟨hi r,r,rfl,rfl⟩
  exact ⟨a,b,ha,hb,h.1 a b (ha.trans hb.symm),
    fun i e => ⟨ma _ ⟨i,e,rfl⟩,mb _ ⟨i,e,rfl⟩⟩⟩

theorem fill {a b c x y z : ℤ} (hx : a ≤ x) (hy : b ≤ y) (hz : c ≤ z)
    (bot : a+b+c ≤ D) (top : D ≤ x+y+z) :
    ∃ i j k, a ≤ i ∧ i ≤ x ∧ b ≤ j ∧ j ≤ y ∧ c ≤ k ∧ k ≤ z ∧ i+j+k=D := by
  let i := min x (D-b-c)
  let j := min y (D-i-c)
  exact ⟨i,j,D-i-j,by unfold j i;omega⟩

theorem rotate (per : Function.Periodic f 3) (sum : f 0+f 1+f 2=D) (i : ℕ) :
    f i+f (i+1)+f (i+2)=D := by
  induction i with
  | zero => exact sum
  | succ i ih =>
    change f (i+1)+f (i+2)+f (i+3)=D
    rw [per i];omega

theorem box_iff : Box lo hi D ↔ ∃ f : ℕ → ℤ, Function.Periodic f 3 ∧
    f 0+f 1+f 2=D ∧ ∀ i, lo i ≤ f i ∧ f i ≤ hi i := by
  constructor
  · intro h
    obtain ⟨a,x,ha,hx,ax,b0⟩ := extrema h 0
    obtain ⟨b,y,hb,hy,by',b1⟩ := extrema h 1
    obtain ⟨c,z,hc,hz,cz,b2⟩ := extrema h 2
    obtain ⟨i,j,k,ai,ix,bj,jy,ck,kz,e⟩ := fill ax by' cz (h.2 a b c ha hb hc).1 (h.2 x y z hx hy hz).2
    refine ⟨fun l => if l%3=0 then i else if l%3=1 then j else k,fun l => by simp,e,?_⟩
    intro l
    dsimp only
    split
    next g => have := b0 l g; omega
    split
    next g => have := b1 l g; omega
    have := b2 l (by omega)
    omega
  rintro ⟨f,rep,e,h⟩
  constructor
  · intro i j he
    have t : f i=f j := by rw [← periodic_mod rep i,he,periodic_mod rep]
    have := h i;have := h j; omega
  intro i j k a b c
  rw [← a,← b,← c,periodic_mod rep,periodic_mod rep,periodic_mod rep] at e
  have := h i;have := h j;have := h k; omega

end E612.Odd.Phase
