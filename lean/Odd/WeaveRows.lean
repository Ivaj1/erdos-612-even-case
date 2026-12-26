import Odd.WeaveDiscount
import Odd.WeaveGeometry
/-! A transition of distance at most two either stays on one label,
crosses a run boundary or passes through a singleton run. -/
namespace E612.Odd.Weave.Rated
open E612.Words Adaptive

set_option maxHeartbeats 2000000
variable {a : Rates} {d : Data} {j b l h m v n : ℕ}

theorem seek (h₀ : start d j 0 = 0) (hm : m < start d j n) :
    ∃ i < n, start d j i ≤ m ∧ m < start d j (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : start d j n ≤ m
    · exact ⟨n,by omega,e,hm⟩
    obtain ⟨i,h,w⟩ := ih (by omega)
    exact ⟨i,by omega,w⟩

theorem boundary (sz : Sound a) (ok : FeeOK a) (hj : j ≤ 2848)
    (rowok : row a d j = true) (hl : l+1 < stop j)
    (jump : owner d j l ≠ owner d j (l+1)) :
    Applies a d j (cell d j l) (cell d j l) (cell d j (l+1)) ∧
    (l+2 < stop j → owner d j (l+1) ≠ owner d j (l+2) →
     Applies a d j (cell d j l) (cell d j (l+1)) (cell d j (l+2))) := by
  simp only [row,header,chunk,Bool.and_eq_true,Nat.beq_eq] at rowok
  obtain ⟨i,hi,lo,lt⟩ := seek rowok.1.1
    (show l < start d j (count d j) by rw [rowok.1.2]; omega)
  have check := Adaptive.atIndex rowok.2 hi
  simp only [zero_add,line,Bool.and_eq_true,Nat.ble_eq] at check
  have eq : start d j (i+1) = l+1 := by
    by_contra hn
    have c := check.1.2
    rw [ite_eq_right (show start d j i ≠ start d j (i+1)-1 by omega)] at c
    exact jump ((repeated_ok (Nat.mod_lt _ bpos) lo (by omega) c).trans
      (repeated_ok (Nat.mod_lt _ bpos) (show start d j i ≤ l+1 by omega) (by omega) c).symm)
  have bridge₀ := check.2
  rw [eq,Nat.add_sub_cancel,ite_eq_right (by omega)] at bridge₀
  rw [Bool.and_eq_true] at bridge₀
  refine ⟨bridge_ok sz ok hj bridge₀.1,?_⟩
  intro hi' hn
  have c := bridge₀.2
  rw [ite_eq_right (by omega),ite_eq_right hn] at c
  exact bridge_ok sz ok hj c

def Spans (a : Rates) (d : Data) (j l h v : ℕ) :=
  cell d j l = cell d j h ∨ ∃ y, Applies a d j (cell d j l) y (cell d j h) ∧
    ∀ w, floorRoom d (cell d j l) y (cell d j h) w ≤ room d (cell d j v) w

theorem spans (sz : Sound a) (ok : FeeOK a) (hj : j ≤ 2848)
    (rowok : row a d j = true) (hh : h < stop j)
    (lo : l ≤ v) (hi : v ≤ h) (short : h ≤ l+2) : Spans a d j l h v := by
  by_cases eq : owner d j l = owner d j h
  · exact Or.inl (congrArg (code d) eq)
  right
  have neq : l ≠ h := by rintro rfl; exact eq rfl
  rcases (show h = l+1 ∨ h=l+2 by omega) with rfl|rfl
  · refine ⟨_,(boundary sz ok hj rowok hh eq).1,?_⟩
    intro w
    rcases (show v=l ∨ v=l+1 by omega) with rfl|rfl <;> unfold floorRoom <;> omega
  by_cases e : owner d j l = owner d j (l+1)
  · have f : cell d j l = cell d j (l+1) := congrArg (code d) e
    have z := (boundary sz ok hj rowok (l:=l+1) hh (fun t => eq (e.trans t))).1
    rw [← f] at z
    refine ⟨_,z,?_⟩
    intro w
    rcases (show v=l ∨ v=l+1 ∨ v=l+2 by omega) with rfl|rfl|rfl <;>
      unfold floorRoom <;> rw [f] <;> omega
  have z := boundary sz ok hj rowok (by omega) e
  by_cases e' : owner d j (l+1) = owner d j (l+2)
  · have f : cell d j (l+1) = cell d j (l+2) := congrArg (code d) e'
    have u := z.1
    rw [f] at u
    refine ⟨_,u,?_⟩
    intro w
    rcases (show v=l ∨ v=l+1 ∨ v=l+2 by omega) with rfl|rfl|rfl <;>
      unfold floorRoom <;> rw [← f] <;> omega
  refine ⟨_,z.2 hh e',?_⟩
  intro w
  rcases (show v=l ∨ v=l+1 ∨ v=l+2 by omega) with rfl|rfl|rfl <;>
    unfold floorRoom <;> omega
end E612.Odd.Weave.Rated
