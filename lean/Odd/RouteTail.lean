import Odd.Route

/-! A run of arbitrarily many triples with the same cap q on both
large layers. Only the two endpoints are needed in the certificate. -/
namespace E612.Odd.Stroke
variable {r d q x a c n m s u v w : ℕ} {b e : Tile}
set_option maxHeartbeats 1600000

theorem prepend (hr : 2 ≤ r) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ua : u ≤ a) (vb : v ≤ x) (wc : w ≤ c)
    (ga : cd a u ≤ r) (prev : b.groups + cd a u ≤ 2*r)
    (ab : cd a u + cd x v ≤ 2*r) (bc : cd x v + cd c w ≤ 2*r)
    (da : d+u ≤ b.size + a + x) (db : d+v = a+x+c)
    {y : ℕ} (dc : d+w ≤ x+c+y)
    (z : Line (2*r) d ⟨c,w⟩ y e s n m) :
    Start (2*r) d b a e s (n+3) (d+v+m) := by
  have ha : At (2*r) d b ⟨a,u⟩ x := ⟨hu,ua,prev,da⟩
  have hb : At (2*r) d ⟨a,u⟩ ⟨x,v⟩ c := ⟨hv,vb,ab,by simpa using db.le⟩
  have hc : At (2*r) d ⟨x,v⟩ ⟨c,w⟩ y := ⟨hw,wc,bc,dc⟩
  rw [show d+v+m = a+(x+(c+m)) by omega]
  exact .cons ha (show 2 + cd a u ≤ 2*r by omega) (.cons hb (.cons hc z))

def EndFits (r d s q c f : ℕ) :=
  f+s ≤ d ∧ d ≤ s+(2*r-2)*q ∧ f ≤ (2*r-s)*q ∧ d+1 ≤ (2*r-s)*q+s+c

theorem constant_tail (hr : 2 ≤ r) (hs : 1 ≤ s) (hs' : s ≤ r) (hq : 1 ≤ q)
    (hm : 1 ≤ m) (hc : 1 ≤ c) (hsize : b.size = c) (hjoin : b.groups + s ≤ 2*r)
    (fit : EndFits r d s q c (c+m*(q-1))) :
    Start (2*r) d b s ⟨c+m*(q-1),q⟩ s (3*m) (m*(d+q)) := by
  induction m generalizing c b with
  | zero => omega
  | succ m ih =>
    obtain ⟨f₁,f₂,f₃,f₄⟩ := fit
    let x := d+1-s-c
    let y := c+(q-1)
    have f : c+(m+1)*(q-1) = y+m*(q-1) := by unfold y; rw [Nat.succ_mul]; omega
    have xq : q ≤ x := by unfold x y at *; omega
    have yq : q ≤ y := by unfold y; omega
    have g : cd x q ≤ 2*r-s := ceil_le hq (by unfold x; omega)
    have h : cd y q ≤ 2*r-s := ceil_le hq (by omega)
    have a : cd x q + cd y q ≤ 2*r := by
      apply cd_add _ _ _ _ hq (by omega) (by omega)
      have hh : (2*r-1)*q = (2*r-2)*q + q :=
        by rw [← Nat.succ_mul, show (2*r-2).succ = 2*r-1 by omega]
      unfold x y
      omega
    have rest : Line (2*r) d ⟨y,q⟩ s ⟨c+(m+1)*(q-1),q⟩ s (3*m) (m*(d+q)) := by
      rw [f]
      by_cases zero : m = 0
      · subst m
        simp only [Nat.zero_mul,Nat.mul_zero,add_zero]
        exact .nil _ _
      exact (ih (c:=y) (b:=⟨y,q⟩) (by omega) (by omega) rfl
        (show cd y q+s ≤ 2*r by omega) ⟨by omega,f₂,by omega,by unfold y; omega⟩).line
    rw [Nat.mul_succ,Nat.succ_mul m (d+q),Nat.add_comm (m*(d+q))]
    have s1 : cd s 1 = s := by simp [cd]
    apply prepend (u:=1) (x:=x) hr (by omega) hq hq hs xq yq
      (by omega) (by omega) (by omega) a _ _ _ rest
    all_goals unfold x y at *; omega

end E612.Odd.Stroke
