import Odd.Exact
import Odd.Small

/-! The truth set at fixed r is closed under divisors. Replicate each vertex
m times in an independent set. Projection preserves edges and a clique cannot
use two vertices in a fibre. Each degree, including the minimum, scales by m. -/
namespace E612.Odd
open SimpleGraph Finset

theorem divisor {r t m : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (hm : 0 < m)
    (h : Claim r (t*m*(3*r-1))) : Claim r (t*(3*r-1)) := by
  classical
  apply from_count hr ht
  intro V _ G _ hc hcl hd
  let z : Fin m := ⟨0,hm⟩
  let _ : Nonempty V := hc.nonempty
  let _ : Nonempty (Fin m) := ⟨z⟩
  let H := G.comap (Prod.fst : V × Fin m → V)
  let up : G →g H := ⟨fun v => (v,z),fun {_ _} e => e⟩
  let down : H →g G := Hom.comap Prod.fst G
  have reach : ∀ x : V × Fin m, H.Reachable x (up x.1) := by
    intro x
    have hpos : 0 < G.degree x.1 := by
      have hmin := G.minDegree_le_degree x.1
      rw [hd] at hmin
      exact (Nat.mul_pos ht (by omega)).trans_le hmin
    obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj _).mp hpos
    exact (show H.Adj x (y,z) from e).reachable.trans
      (show H.Adj (y,z) (up x.1) from e.symm).reachable
  have con : H.Connected := by
    constructor
    intro x y
    exact (reach x).trans (((hc x.1 y.1).map up).trans (reach y).symm)
  have cl : H.CliqueFree (2*r+1) := by
    intro s hs
    apply hcl (s.image Prod.fst)
    constructor
    · intro i hi j hj hij
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      exact hs.1 hx hy (fun e => hij (congrArg Prod.fst e))
    · rw [card_image_iff.mpr,hs.2]
      intro x hx y hy eq
      by_contra ne
      have adj : G.Adj x.1 y.1 := hs.1 hx hy ne
      exact adj.ne eq
  have deg : ∀ v : V × Fin m, H.degree v = G.degree v.1 * m := by
    intro v
    have hn : H.neighborFinset v = G.neighborFinset v.1 ×ˢ (univ : Finset (Fin m)) := by
      ext w
      simp [H]
    rw [← card_neighborFinset_eq_degree,hn,card_product,card_univ,Fintype.card_fin,
        card_neighborFinset_eq_degree]
  have md : H.minDegree = t*m*(3*r-1) := by
    obtain ⟨v,hv⟩ := H.exists_minimal_degree_vertex
    obtain ⟨x,hx⟩ := G.exists_minimal_degree_vertex
    rw [mul_right_comm,← hd]
    apply le_antisymm
    · exact (H.minDegree_le_degree (x,z)).trans_eq (by rw [deg,hx])
    · rw [hv,deg]
      exact Nat.mul_le_mul_right _ (G.minDegree_le_degree _)
  have diam : G.diam ≤ H.diam := by
    obtain ⟨x,y,eq⟩ := G.exists_dist_eq_diam
    obtain ⟨p,hp⟩ := con.exists_walk_length_eq_dist (up x) (up y)
    have hxy : G.dist x y ≤ (p.map down).length := G.dist_le (p.map down)
    rw [Walk.length_map,hp,eq] at hxy
    exact hxy.trans (dist_le_diam (H.connected_iff_ediam_ne_top.mp con))
  have bound := exact_diameter hr (Nat.mul_pos ht hm) h _ H con cl md
  rw [Fintype.card_prod,Fintype.card_fin,← mul_assoc,mul_right_comm _ m] at bound
  have val := Nat.le_of_mul_le_mul_right bound hm
  exact (Nat.mul_le_mul_left _ (by omega : G.diam ≤ H.diam+1)).trans
    (val.trans (Nat.le_add_right _ _))

theorem multiple {r t m : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (hm : 0 < m)
    (h : ¬Claim r (t*(3*r-1))) : ¬Claim r (t*m*(3*r-1)) :=
  fun h' => h (divisor hr ht hm h')

end E612.Odd
