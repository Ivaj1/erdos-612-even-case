import Odd.WeaveFlex

namespace E612.Odd.Weave
open Joint (Spec)

def fixed (a : Spec) : Rated.Rates := ⟨a,a.credit,fee a,radius a⟩

theorem fixed_node (g : Spec) (P : Book) (D : Data) (bits r i j k s h z : Nat) :
    Rated.node (fixed g) P D bits r i j k s h z = node g P D bits r i j k s h z := by
  induction r generalizing i j k s h z with
  | zero => rfl
  | succ r ih =>
    simp only [Rated.node,node,ih]
    rfl

theorem fixed_chart {g : Spec} {P : Book} {d : Data} {x y : Nat} (q : Chart g P d x y) :
    Rated.Chart (fixed g) P d x y := by
  intro i lo hi l a b
  simp only [Rated.root,fixed_node]
  exact q i lo hi l a b

theorem fixed_rows {g : Spec} {d : Data} {x y : Nat} (q : Slice (row g d) x y) :
    Slice (Rated.row (fixed g) d) x y := q

end E612.Odd.Weave
