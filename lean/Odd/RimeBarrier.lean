import Odd.StripBlock

/-! An obstruction for prices with the original strip reserve. A path
has two free ends and need not close up. No graph counterexample is
inferred from a path. The definition here has no minimum rank. -/
namespace E612.Odd.Cross.Strip.Barrier
set_option maxHeartbeats 5000000
variable {r x L z R : ℕ} {F : ℕ → ℕ → ℚ} {C : ℤ}
abbrev Directions := List (ℕ × ℕ × ℕ)

structure Fits (r : ℕ) (F : ℕ → ℕ → ℚ) : Prop where
  size : ∀ x L, |F x L| ≤ reserve r (reach r (degree r) x L)
  step : ∀ {L x y z R p q w}, Run r (degree r) L x y z R p q w →
    F R z - F x L ≤ 2*((r:ℚ)+1)*cost r 9 p q w

def legal (r x L y z R p q w : ℕ) :=
  let d := degree r
  decide (0<p ∧ 0<q ∧ 0<w ∧ L+x+y=d+p ∧ x+y+z=d+q ∧ y+z+R=d+w ∧
    x*q+y*p ≤ 2*r*p*q ∧ y*w+z*q ≤ 2*r*q*w ∧ lit r d L x ∧ lit r d z R ∧
    0<L ∧ 0<x ∧ 0<z ∧ 0<R)

def weight (r p q w : ℕ) : ℤ := (r:ℤ)*((p:ℤ)+q+w-27)+9-q

def path (r R z : ℕ) : ℕ → ℕ → ℤ → Directions → Bool
  | x,L,c,[] => decide (x=R ∧ L=z ∧ c=0)
  | x,L,c,(p,q,w)::rest =>
    let u := x+w-q
    let v := L+q-p
    legal r x L (degree r+p-L-x) v u p q w &&
      path r R z u v (c-weight r p q w) rest

theorem along (h : Fits r F) {ds : Directions} (ok : path r R z x L C ds = true) :
    F R z - F x L ≤ 2*((r:ℚ)+1)*C := by
  induction ds generalizing x L C with
  | nil =>
    simp only [path,decide_eq_true_eq] at ok
    rcases ok with ⟨rfl,rfl,rfl⟩
    simp
  | cons dir ds ih =>
    obtain ⟨p,q,w⟩ := dir
    simp only [path,Bool.and_eq_true,legal,decide_eq_true_eq] at ok
    obtain ⟨⟨pp,pq,pw,le,eq,ri,one,two,inc,out,live⟩,more⟩ := ok
    have t := h.step (L:=L) (x:=x) (y:=degree r+p-L-x) (z:=L+q-p) (R:=x+w-q)
      (p:=p) (q:=q) (w:=w) ⟨⟨pp,pq,pw,le,eq,ri,one,two⟩,inc,out,live⟩
    have v := ih more
    unfold weight at v
    unfold cost at t
    push_cast at v t
    linarith only [v,t]

theorem exclude (r x L R z : ℕ) (C : ℤ) (ds : Directions)
    (ok : path r R z x L C ds = true)
    (neg : reserve r (reach r (degree r) x L) + reserve r (reach r (degree r) R z) +
      2*((r:ℚ)+1)*C < 0) : ¬ ∃ F, Fits r F := by
  rintro ⟨F,h⟩
  linarith only [(abs_le.mp (h.size R z)).1,(abs_le.mp (h.size x L)).2,along h ok,neg]
end E612.Odd.Cross.Strip.Barrier
