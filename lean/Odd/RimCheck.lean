import Odd.RimPad
import Odd.WeaveTransfer

/-! Four slopes per vertical strip and the first row of packed labels. -/
namespace E612.Odd.Rim
open E612.Words Adaptive Weave
set_option maxHeartbeats 2000000

def ceiling (p : Pad) (v : ℕ) :=
  Nat.beq (ones 35 * H &&& ge 35 (lab v) (ones 35*(p.top+1))) 0

def rowOK (p : Pad) (d : Data) :=
  loop (fun i => ceiling p (cell d 0 i)) 5695

def floorOK (p : Pad) (P : Grid.Surface) :=
  loop (fun j => loop (fun v =>
    decide ((p.low:ℤ) ≤ 65536+Grid.slope P j ((v:ℤ)-2))) 4) 2848

theorem decode {p : Pad} (ht : p.top ≤ 1000000) (v u : ℕ)
    (h : ceiling p v = true) (hu : 1 ≤ u) (hu' : u ≤ 36) :
    dig (lab v) (u-1) ≤ p.top := by
  by_cases e : u = 36
  · rw [e,show 36-1 = 35 by rfl,dig_cap]; omega
  have hh : u-1 < 35 := by omega
  unfold ceiling at h
  rw [Nat.beq_eq] at h
  have := (flag_ge (Adaptive.small v) (Has.const 35 (p.top+1))
    (fun z hz => by have := bound v (i:=z) (by omega); unfold H; omega)
    (fun _ _ => by unfold H; omega) hh).not.mp (clear h hh)
  omega

theorem check {p : Pad} {ρ : Hex.Plan} {d : Data} {T : Joint.Sheet ρ.s}
    (ht : p.top ≤ 1000000) (g : T.G = Link.read ρ (Rated.labels d))
    (h : rowOK p d = true) (hh : floorOK p T.P = true) : Border T p := by
  constructor
  · intro l u hl hl' hu hu'
    have a := Adaptive.atIndex h (show l.toNat < 5695 by omega)
    have b := decode ht (cell d 0 l.toNat) u.toNat a (by omega) (by omega)
    rw [g]
    unfold Link.read Rated.labels
    exact le_trans (min_le_right _ _) (by exact_mod_cast b)
  intro j l hj hj' hl hl'
  have a := Adaptive.atIndex hh (show j.toNat < 2848 by omega)
  have b := Adaptive.atIndex a (show (l+2).toNat < 4 by omega)
  have c := of_decide_eq_true b
  rw [show (j.toNat:ℤ) = j by omega,show ((l+2).toNat:ℤ)-2=l by omega] at c
  exact c

end E612.Odd.Rim
