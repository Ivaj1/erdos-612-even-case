import Odd.TileSector

/-! Only rank sequences change. The centred widths and excesses are
those in JumpWalk. All three contacts at every step are tested anew. -/
namespace E612.Odd.Sector
open Port Jump
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option Elab.async false

def relabel (j : ℕ) (runs : List (ℕ × ℕ)) (l : List Port.Step) : List Port.Step :=
  List.zipWith (fun r v => (r,translate j v.2))
    (runs.flatMap fun v => List.replicate v.2 v.1) l

def path8 := relabel 240 [(55,100),(54,3),(52,6),(50,12),(48,6),(47,3),(46,10)] mixed8_46
def path9 := relabel 1278 [(50,82),(49,18),(48,3),(47,3),(46,6),(45,6),
    (44,3),(43,3),(42,7)] mixed9_42

theorem sample8 : Test 0 85 8 46 55 6 (900,12) path8 = true := by decide +kernel
theorem sample9 : Test 0 192 9 42 50 8 (1953,14) path9 = true := by decide +kernel

theorem must8 (P : Family) (h : ∀ r, 46 ≤ r → r ≤ 85 → Port.Good 85 r 8 (P r)) :
    Large P (mark P 85 8) 0 85 8 46 55 (1/6) :=
  variation (fun r l u => h r l (by omega)) sample8 (by decide) (by norm_num)

theorem must9 (P : Family) (h : ∀ r, 42 ≤ r → r ≤ 192 → Port.Good 192 r 9 (P r)) :
    Large P (mark P 192 9) 0 192 9 42 50 (1/8) :=
  variation (fun r l u => h r l (by omega)) sample9 (by decide) (by norm_num)

/-- Inside ONE open sector, even the antisymmetric part cannot have a
common additive rank correction. No condition is imposed elsewhere. -/
def Uniform (P : Family) (H t L J : ℕ) := ∃ B : ℕ → ℝ, ∀ r s a b,
  L ≤ r → r < s → s ≤ J → region H t a b →
  flux P s a b - flux P r a b = B s - B r

theorem incompatible {P : Family} {H t L J : ℕ} {ε : ℝ}
    (e : Large P (mark P H t) 0 H t L J ε) (p : 0<ε) (v : region H t (up H t) (dn H t)) :
    ¬ Uniform P H t L J := by
  obtain ⟨r,s,a,b,l,u,_,h,c,cost⟩ := e
  rintro ⟨B,f⟩
  change thin H t a b at c
  unfold mark at cost
  rw [f _ _ _ _ l u h v, f _ _ _ _ l u h c.1] at cost
  linarith

theorem excluded8 (P : Family) (h : ∀ r, 46 ≤ r → r ≤ 85 → Port.Good 85 r 8 (P r)) :
    ¬ Uniform P 85 8 46 55 :=
  incompatible (must8 P h) (by norm_num) (by unfold region up dn; decide)

theorem excluded9 (P : Family) (h : ∀ r, 42 ≤ r → r ≤ 192 → Port.Good 192 r 9 (P r)) :
    ¬ Uniform P 192 9 42 50 :=
  incompatible (must9 P h) (by norm_num) (by unfold region up dn; decide)

def phase8_1 := relabel 240 [(55,101),(54,3),(52,6),(50,12),(48,6),(47,3),(46,9)] mixed8_46
theorem check8_1 : Test 1 85 8 46 55 6 (900,12) phase8_1 = true := by decide +kernel

def phase8_2 := relabel 240 [(55,102),(54,3),(52,6),(50,12),(48,6),(47,3),(46,8)] mixed8_46
theorem check8_2 : Test 2 85 8 46 55 6 (900,12) phase8_2 = true := by decide +kernel

theorem three8 (P : Family) (h : ∀ r, 46 ≤ r → r ≤ 85 → Port.Good 85 r 8 (P r)) :
    ∀ j, j≤2 → Large P (fun _ => 0) j 85 8 46 55 (1/3) := by
  intro j hj
  have z : ∀ r, 46 ≤ r → r ≤ 55 → Port.Good 85 r 8 (P r) := fun r l u => h r l (by omega)
  interval_cases j
  · exact absolute z sample8 (by decide) (by norm_num)
  · exact absolute z check8_1 (by decide) (by norm_num)
  · exact absolute z check8_2 (by decide) (by norm_num)

def phase9_1 := relabel 1278 [(50,83),(49,18),(48,3),(47,3),(46,6),(45,6),(44,3),(43,3),(42,6)] mixed9_42
theorem check9_1 : Test 1 192 9 42 50 8 (1953,14) phase9_1 = true := by decide +kernel

def phase9_2 := relabel 1278 [(50,84),(49,18),(48,3),(47,3),(46,6),(45,6),(44,3),(43,3),(42,5)] mixed9_42
theorem check9_2 : Test 2 192 9 42 50 8 (1953,14) phase9_2 = true := by decide +kernel

theorem three9 (P : Family) (h : ∀ r, 42 ≤ r → r ≤ 192 → Port.Good 192 r 9 (P r)) :
    ∀ j, j≤2 → Large P (fun _ => 0) j 192 9 42 50 (1/4) := by
  intro j hj
  have z : ∀ r, 42 ≤ r → r ≤ 50 → Port.Good 192 r 9 (P r) := fun r l u => h r l (by omega)
  interval_cases j
  · exact absolute z sample9 (by decide) (by norm_num)
  · exact absolute z check9_1 (by decide) (by norm_num)
  · exact absolute z check9_2 (by decide) (by norm_num)

end E612.Odd.Sector
