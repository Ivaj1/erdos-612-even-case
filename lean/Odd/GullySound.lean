import Odd.GullyMove
import Odd.GullySlope
import Odd.GullyPass
import Odd.GullyProjection

/-! Use the lexicographic maxima reduction with two intervals per triple.
The first is either empty or the isolated collar row. The second is
tiled without gaps into stripes of height at most 240. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open Fixed
set_option maxHeartbeats 4400000
variable {s : Stream} {a b x z p q w : ℕ}

def Complete (s : Stream) (a b : ℕ) : Prop :=
  ∀ q, 7 ≤ q → q ≤ 36 → Pass s a b q 0 11881

theorem necessary (ha : 193≤a) (f : Front a b x z q p w) (k : ¬ cheap a p q w) :
    needed a b p q w = true := by
  simp only [needed,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not]
  exact ⟨⟨⟨required f,k⟩,(first_ok f).trans (last_ok f ha)⟩,
    (lower f ha).trans (upper f ha)⟩

theorem covered (ha : 193≤a) (c : Complete s a b)
    (t : Scheduled a b p q w) (f : Front a b x z q p w) : check s a b p q w = true := by
  have hp := t.pb
  have hw := t.wb
  have pp := t.pp
  have pw := t.wp
  let n := (p-1)*109+(w-1)
  have e := c q t.lo t.hi n (Nat.zero_le _) (by unfold n;omega)
  dsimp only at e
  rw [show n/109+1=p by unfold n;omega,show n%109+1=w by unfold n;omega] at e
  rcases e with ⟨high,big⟩|u|v|yes
  · have := t.short high;omega
  · exact (u (necessary ha f t.hard)).elim
  · have rev : ¬ cheap a w q p := by
      have e : cap w q p = cap p q w := by unfold cap;omega
      unfold cheap
      rw [e,show w+q+p=p+q+w by omega]
      exact t.hard
    exact (v (necessary ha f.reverse rev)).elim
  exact yes

theorem pays (h : Good s a b) (c : Complete s a b)
    (t : Scheduled a b p q w) (f : Front a b x z q p w) :
    Paid (s.rate a b) a x (z+p-q) (x+w-q) z p q w := by
  have e := covered h.low c t f
  simp only [check,Bool.and_eq_true] at e
  rcases projected f h.low h.ordered with ⟨hc,hp,hz⟩ | ⟨l,u⟩
  · have g := e.1
    rw [ite_eq_left ⟨hc,hp⟩] at g
    exact transfer h f (by omega) (by omega) (by decide) (by omega) (by omega) g
  let m := start a b p q w
  let n := stop a b p q w+1-m
  let i := (z-m)/240
  have v : first a b p q w ≤ m := by
    have w := (live f).2.2.2.2.2.1
    have hh := lower f h.low
    unfold m start
    dsimp only
    split_ifs <;> omega
  have firstPos : 0<first a b p q w ∧ q<first a b p q w+p := by unfold first;omega
  have r : i<(n+239)/240 := by unfold i n m;omega
  have pass := List.all_eq_true.mp e.2 i (List.mem_range.mpr r)
  exact transfer h f (lo:=m+i*240) (len:=min 240 (n-i*240))
    (by unfold i m;omega) (by unfold i n m;omega)
    (by omega) (by omega) (by omega) pass

theorem block (h : Good s a b) (c : Complete s a b) : Block a b (s.rate a b) := by
  apply (leaders_iff h.low h.ordered).mpr
  refine ⟨Stream.smooth h,Stream.size h,?_⟩
  intro p q w x z t u tight _
  exact pays h c t ((tight_iff t u).mp tight)
end E612.Odd.Cross.Strip.Slab.Gully
