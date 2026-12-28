import Bridges
/-! A signed account for disjoint concatenations. Adjacent bridges may borrow
    from each other. Only the total score enters the conclusion. -/
namespace E612.Balance
open HalfCore Excursion
open Ledger (Word)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {M r : Int} {a u g : HalfCore.Seq} {j n k l : Nat}

inductive Parts (r : Int) (a u : HalfCore.Seq) : Nat → Nat → Int → Prop
  | core (j : Nat) (h : inner r a u j) : Parts r a u j 3 0
  | bridge (j k : Nat) (h : ready r a j) (f : ready r a (j+k)) :
      Parts r a u j k (score r a j k)
  | join {j k l : Nat} {b c : Int} : Parts r a u j k b → Parts r a u (j+k) l c →
      Parts r a u j (k+l) (b+c)

theorem totalPay (s : Word r a u) (p : UnitPrice r M a g)
    {b : Int} (h : Parts r a u j k b) : M*b ≤ 13*net r M a g j k := by
  induction h with
  | core i f =>
    have := insideNet s p f
    rw [Int.mul_zero]; omega
  | bridge i l f v => exact payBridge s p f v
  | join a b ha hb =>
    rw [plusNet,Int.mul_add]
    omega

theorem closed (s : Word r a u) (pa : per n a) (hn : 0<n)
    {b : Int} (h : Parts r a u j n b) :
    b≤624*(total a 0 n-9*r*n) := by
  obtain ⟨M,g,p,pg⟩ := priceExists s pa hn
  have v := totalPay s p h
  have t : tag r M a g (j+n)=tag r M a g j := by
    unfold tag
    rw [show j+n+1=j+1+n by omega,pa,pa,pg,pg]
  unfold net at v
  rw [t,(round (r:=r) pa j).1] at v
  apply Int.le_of_mul_le_mul_left _ p.pos
  grind

theorem paid (s : Word r a u) (pa : per n a) (hn : 0<n)
    {b : Int} (h : Parts r a u j n b) (pos : 0≤b) :
    9*r*n≤total a 0 n := by have := closed s pa hn h; omega

theorem arbitraryLength (s : Word r a u) (j k : Nat)
    (l : ready r a j) (v : ready r a (j+(1+3*k)))
    (ok : ∀ t, t<k → 28≤u (j+1+3*t+1)+u (j+1+3*t+2)) :
    ∃ b, Parts r a u j (1+3*k) b ∧ 6*(5*r-64)≤b :=
  ⟨_,.bridge _ _ l v,stationary s l v (feesNonneg s ok)⟩

def seed (u : HalfCore.Seq) (j : Nat) :=
  14≤u (j+2) ∧ u (j+1)+u (j+2)+u (j+3)<27

theorem apartSeeds (s : Word r a u) (h : seed u j) :
    ¬seed u (j+1) ∧ ¬seed u (j+2) := by
  obtain ⟨l,g,_⟩ := seeded s h.1 h.2
  have t := s.triple (j+1)
  have w := s.hr; have hp := s.hu (j+1)
  unfold ready endSmall at l g
  simp only [Nat.add_assoc,Nat.reduceAdd] at t g hp
  constructor
  · intro a
    have e := (seeded s a.1 a.2).1.1
    unfold endSmall at e
    rw [show j+1+1=j+2 by omega] at e
    omega
  intro a
  have e := (seeded s a.1 a.2).1.2
  unfold endSmall at e
  omega

theorem missing (s : Word r a u) (pa : per n a) (pu : per n u)
    (bad : total a 0 n<9*r*n) :
    (∃ i, seed u i) ∧ ∀ {i b}, Parts r a u i n b → b≤ -624 := by
  obtain ⟨i,_,_,_,h,m⟩ := critical s pa pu bad
  have hn : 0<n := by
    by_cases f : n=0
    · subst n; simp [total] at bad
    omega
  refine ⟨⟨i,h,m⟩,?_⟩
  intro j b z
  have := closed s pa hn z
  omega
end E612.Balance
