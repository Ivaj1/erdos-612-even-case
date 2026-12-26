import Odd.GullyProjection

/-! Fix all three excesses and a row. The projections used in the
maximizer argument have no holes. This includes the equality exception
in the second lower guard, which can only be the first positive column. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open Fixed Finset
set_option maxHeartbeats 4000000
variable {a b p q w x z l h : ℕ}

def Active (a b p q w x z : ℕ) := Slot a b p q w x z ∧ Tight a b p q w x z

theorem affine (lo : l≤x) (hi : x≤h) (pos : 0<den a b l z q) :
    den a b l z q+(x-l)=den a b x z q ∧
    den a b x z q+(h-x)=den a b h z q := by
  unfold den at *
  dsimp only at *
  omega

theorem between (lo : l≤x) (hi : x≤h)
    (left : Active a b p q w l z) (right : Active a b p q w h z) :
    Active a b p q w x z := by
  obtain ⟨u,tu⟩ := left
  obtain ⟨v,tv⟩ := right
  obtain ⟨i,j⟩ := affine lo hi u.pos
  have dl : den a b l z q ≤ den a b x z q := by omega
  have dh : den a b x z q ≤ den a b h z q := by omega
  have g : q*x≤den a b x z q*p := by
    rcases le_total q p with lp|lp
    · have t := Nat.mul_le_mul_left (x-l) lp
      rw [Nat.sub_mul,Nat.sub_mul,mul_comm x q,mul_comm l q] at t
      rw [←i,Nat.add_mul,Nat.sub_mul]
      have := u.left;omega
    have t := Nat.mul_le_mul_left (h-x) lp
    rw [Nat.sub_mul,Nat.sub_mul,mul_comm h q,mul_comm x q] at t
    have e := v.left
    rw [←j,Nat.add_mul,Nat.sub_mul] at e
    have := Nat.mul_le_mul_left q hi
    omega
  refine ⟨⟨u.xp.trans_le lo,u.zp,hi.trans_lt v.xb,u.zb,u.xl.trans lo,hi.trans v.xh,
    u.zl,u.zh,u.pos.trans_le dl,u.dl.trans dl,dh.trans v.dh,u.lhs,
    u.rhs.trans_le (Nat.add_le_add_right lo _),g,u.right.trans (Nat.mul_le_mul_right _ dl),?_,?_⟩,?_⟩
  · have := v.ll;unfold lit at *;omega
  · have := v.rr;unfold lit at *;omega
  intro high
  obtain ⟨m,n⟩ := tu high
  obtain ⟨r,s⟩ := tv high
  constructor
  · by_cases e : z+p=q+1
    · exact .inl e
    right
    have um := m.resolve_left e
    have vr := r.resolve_left e
    rcases le_total (p-1) q with lp|lp
    · have t := Nat.mul_le_mul_right (x-l) lp
      rw [Nat.mul_sub,Nat.mul_sub] at t
      rw [←i,Nat.mul_add,Nat.mul_sub]
      have := Nat.mul_le_mul_left q lo
      omega
    have t := Nat.mul_le_mul_right (h-x) lp
    rw [Nat.mul_sub,Nat.mul_sub] at t
    rw [←j,Nat.mul_add,Nat.mul_sub] at vr
    omega
  · rcases s with s|s
    · have := u.rhs;left;omega
    exact .inr ((Nat.mul_le_mul_left _ dh).trans_lt s)

structure Edges (a b p q w z l h : ℕ) : Prop where
  left : Active a b p q w l z
  right : Active a b p q w h z
  order : l≤h
  before : ¬ Active a b p q w (l-1) z
  after : ¬ Active a b p q w (h+1) z

theorem Edges.mem (e : Edges a b p q w z l h) : Active a b p q w x z ↔ l≤x ∧ x≤h := by
  constructor
  · intro t
    constructor
    · by_contra! o
      exact e.before (between (by omega) (by omega) t e.left)
    by_contra! o
    exact e.after (between (by omega) (by omega) e.right t)
  exact fun ⟨l,h⟩ => between l h e.left e.right

theorem endpoints (v : Active a b p q w x z) : ∃ l h, Edges a b p q w z l h := by
  classical
  let s := (range (width b)).filter fun i => Active a b p q w i z
  have mem (i) : i ∈ s ↔ Active a b p q w i z :=
    ⟨fun u => (mem_filter.mp u).2,fun u => mem_filter.mpr ⟨mem_range.mpr u.1.xb,u⟩⟩
  have ne : s.Nonempty := ⟨x,(mem x).mpr v⟩
  have ll := (mem _).mp (s.min'_mem ne)
  have rr := (mem _).mp (s.max'_mem ne)
  refine ⟨s.min' ne,s.max' ne,ll,rr,s.min'_le _ (s.max'_mem ne),?_,?_⟩
  · intro e
    have t := s.min'_le _ ((mem _).mpr e)
    have := ll.1.xp
    omega
  intro e
  have t := s.le_max' _ ((mem _).mpr e)
  omega
end E612.Odd.Cross.Strip.Slab.Gully
