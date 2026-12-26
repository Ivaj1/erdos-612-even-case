import Odd.WeaveLower
import Odd.WeaveTransfer

/-! A route for testing different heights. The slope floor is no longer
supplied by the previously verified T8 or T9 plane. -/
namespace E612.Odd.Weave.Rated
open E612.Words Adaptive Hex
open Vary (Tariff)
set_option maxHeartbeats 3000000
variable {a : Rates} {P : Book} {d : Data} {j l i k : ℕ}
variable {ρ : Plan} {M : Tariff} {F : Book}

theorem lower_ok (rowok : row a d j = true) (lt' : l < stop j) (hi' : lower d j = true) :
    33423 ≤ rise (cell d j l) := by
  simp only [row,header,chunk,Bool.and_eq_true,Nat.beq_eq] at rowok
  obtain ⟨i,hi,lo,lt⟩ := seek rowok.1.1
    (show l < start d j (count d j) by rw [rowok.1.2]; omega)
  unfold lower at hi'
  have floor := Adaptive.atIndex hi' hi
  rw [Nat.ble_eq] at floor
  by_cases e : l = start d j (i+1)-1
  · rw [e]; exact floor
  have check := Adaptive.atIndex rowok.2 hi
  simp only [zero_add,line,Bool.and_eq_true,Nat.ble_eq] at check
  have c := check.1.2
  rw [ite_eq_right (show start d j i ≠ start d j (i+1)-1 by omega)] at c
  have eq := repeated_ok (Nat.mod_lt _ bpos) lo (by omega) c
  unfold cell owner
  rw [eq]
  exact floor

variable (sz : Sound a) (anc : Anchor P) (chart : Chart a P d 0 60)
    (rows : Slice (row a d) 0 2848) (test : Slice (lower d) 0 2848)
include sz anc chart rows test

theorem rise_bounds (h : i+j+k+1=2848) :
    33423 ≤ 65536+(shape P i (j+1)-shape P i j) ∧
    65536+(shape P i (j+1)-shape P i j) ≤ 131071 := by
  have good := (every sz anc chart (s:=0) (I:=k) (J:=i) (K:=j) (by omega) (by decide)).1.1.1
  have lo := lower_ok (l:=2*j+0) (rows i (by omega) (by omega)) (by unfold stop;omega)
    (test i (by omega) (by omega))
  have up := rise_bound (cell d i (2*j+0))
  rw [shape_lower P (by omega),shape_lower P (by omega),
      show 2848-i-(j+1)=k by omega,show 2848-i-j=k+1 by omega]
  simp only [S,ite_true,add_zero,Nat.sub_zero] at good up lo
  omega

theorem all_slopes (x l : ℤ) :
    33423 ≤ 65536+Grid.slope (plane P) x l ∧
    65536+Grid.slope (plane P) x l ≤ 131071 := by
  let i := rem (x+l%2)
  let j := rem (l/2)
  have hi : i < 2848 := by unfold i rem; omega
  have hj : j < 2848 := by unfold j rem; omega
  rw [Grid.slope,height_pair P (i:=i) (j:=j) rfl rfl,rep_plane P (i:=i) (j:=j) rfl rfl]
  by_cases lo : i+j < 2848
  · exact rise_bounds sz anc chart rows test (k:=2847-i-j) (by omega)
  have h := rise_bounds sz anc chart rows test (i:=2848-i) (j:=2848-(j+1)) (k:=i+j-2848) (by omega)
  rw [shape_upper P (by omega) (by omega) (by omega),
      shape_upper P (by omega) (by omega) (by omega)]
  rw [shape_lower P (by omega),shape_lower P (by omega),
    show 2848-(j+1)+1=2848-j by omega,
    show 2848-(2848-i)-(2848-j)=i+j-2848 by omega,
    show 2848-(2848-i)-(2848-(j+1))=i+(j+1)-2848 by omega] at h
  have e := V_swap P (2848-j) (2848-i) (i+j-2848)
  have f := V_swap P (2848-(j+1)) (2848-i) (i+(j+1)-2848)
  omega

omit sz anc chart rows test in
theorem graph {r : ℕ} (hp : Safe ρ) (paid : Vary.Paid ρ M) (en : Vary.Enough ρ M)
    (sized : Sound (rates ρ M F)) (ft : Fits ρ M F)
    (anchored : Anchor P) (geom : Chart (rates ρ M F) P d 0 60)
    (rb : Slice (row (rates ρ M F) d) 0 2848) (lb : Slice (lower d) 0 2848)
    (hr : ρ.rank ≤ r) : Claim r (ρ.s.t*(3*r-1)) := by
  have ok := certificate sized ft anchored geom rb rfl
  let T : Joint.Sheet ρ.s :=
    { P := plane P
      G := Link.read ρ (labels d)
      P_bounds := plane_limits P
      cyclic := cycle P
      slope := all_slopes sized anchored geom rb lb
      G_bounds := by
        intros
        unfold Link.read
        exact ⟨by positivity, by exact_mod_cast min_le_left _ _⟩
      transfer := by
        intro j l u w hj hj' hl hl' hu hu' hw hw' adm
        have t := (Vary.active ok hj hj' hl hl' hu hu' hw hw' adm).1
        have b : ρ.s.credit w ≤ M.credit w := en ⟨w,hw'⟩ hw
        dsimp only at t
        omega }
  exact Vary.graph T hp paid en ok hr

end E612.Odd.Weave.Rated
