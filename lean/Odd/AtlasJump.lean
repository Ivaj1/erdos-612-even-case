import Odd.AtlasSurfaces
/-! An obstruction to rescaling the rank-1600 surface for the lattice proof.
Both jumps occur in the same legal cyclic word, which has surplus mass. -/
namespace E612.Odd.Cross.Strip.Mesh.Jump
open Scalar Palette
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
def widths (i : ℕ) := ([371, 1187, 3654, 375, 1176, 5202, 727, 1288, 3194, 736, 1276, 5202] : List ℕ).getD (i%12) 0
def extra (i : ℕ) := ([1558, 10, 14, 3, 1551, 1903, 2015, 7, 16, 4, 2012, 1647] : List ℕ).getD (i%12) 0
def used (i : ℕ) := ([1, 119, 261, 125, 1, 3, 1, 184, 200, 184, 1, 4] : List ℕ).getD (i%12) 0

private def row (i : ℕ) :=
  let a := widths i
  let b := widths (i+1)
  let c := widths (i+2)
  let p := extra i
  let q := extra (i+1)
  let w := extra (i+2)
  let m := used (i+1)
  0<a ∧ 0<p ∧ a+b+c=5202+q ∧ m≤386 ∧ b ≤ m*q ∧ b+a ≤ m*q+(386-m)*p ∧
    b+c ≤ m*q+(386-m)*w ∧ b+a+c ≤ m*q+(386-m)*(p+w)

private instance (i : ℕ) : Decidable (row i) := by unfold row;infer_instance

private theorem all (i : ℕ) : row i := by
  have check : ∀ j : Fin 12, row j.val := by decide +kernel
  have h := check ⟨i%12,Nat.mod_lt _ (by decide)⟩
  have a : (i%12+1)%12=(i+1)%12 := by omega
  have b : (i%12+2)%12=(i+2)%12 := by omega
  simpa only [row,widths,used,extra,a,b,Nat.mod_mod] using h

theorem legalWord : Word 386 5202 12 widths extra := by
  refine ⟨by decide,fun i => ?_,fun i => ?_,fun i => (all i).1,fun i => (all i).2.1,
    fun i => (all i).2.2.1,fun i => ⟨used (i+1),(all i).2.2.2⟩⟩
  · simp [widths]
  · simp [extra]

theorem legalColours (i : ℕ) :
    Legal 386 (code (widths i) (extra i) 5202)
      (code (widths (i+1)) (extra (i+1)) 5202)
      (code (widths (i+2)) (extra (i+2)) 5202) :=
  legal (by decide) (legalWord.live (i+1)) (legalWord.above i) (legalWord.above (i+1))
    (legalWord.above (i+2)) (legalWord.eq i).ge
    (legalWord.previous i) (legalWord.rule i) (legalWord.rule (i+1))

theorem surplus : ¬ failed 193 9 12 widths := by unfold failed; decide +kernel

def fs := (middleData ++ middlePatch.extra).map face
noncomputable def F (x z : ℕ) := pot fs (x / scale 193) (z / scale 193)
private theorem sheet : Sheet middle fs :=
  certified_sheet (s:=middle) (p:=middlePatch) (hints:=middleHints)
    (.inr (.inr rfl)) middleChecked.2 middleFinite middleBoundary

private def pt (x z : ℕ) := loc (x / scale 193) (z / scale 193)
private theorem evaluate {x z n : ℕ} (f : n ∈ middleData)
    (u : inside (pt x z)) (v : (face n).has (pt x z)) :
    F x z = (face n).atP (pt x z) := by
  have g : face n ∈ fs := List.mem_map.mpr ⟨n,List.mem_append_left _ f,rfl⟩
  exact (sheet.direct u).trans (sheet.ch.value sheet.dom g v)

private def n374 : ℕ :=
  11659736153201950840241530614874024153011626285172001971831520190622570826328011796575120001766034165880611053396904
private theorem face374 : n374 ∈ middleData :=
  List.mem_of_getElem? (i:=374) (by decide +kernel)

private def n364 : ℕ :=
  11659736153201950840241530614874024153011887629011701848230086490554256483635011534292095402098950000000629685000000
private theorem face364 : n364 ∈ middleData :=
  List.mem_of_getElem? (i:=364) (by decide +kernel)

private def n25 : ℕ :=
  10219295600603993620676220699650000000010691778089403498250000000629685000000010124113370204197900000000699650000000
private theorem face25 : n25 ∈ middleData :=
  List.mem_of_getElem? (i:=25) (by decide +kernel)

theorem rise : F 1187 371 < F 1176 375 := by
  rw [evaluate (x:=1187) (z:=371) face374 (by unfold inside;decide +kernel)
        (by unfold T.has;decide +kernel),
      evaluate (x:=1176) (z:=375) face364 (by unfold inside;decide +kernel)
        (by unfold T.has;decide +kernel)]
  decide +kernel

theorem fall : F 1276 736 < F 1288 727 := by
  rw [evaluate (x:=1276) (z:=736) face25 (by unfold inside;decide +kernel)
        (by unfold T.has;decide +kernel),
      evaluate (x:=1288) (z:=727) face25 (by unfold inside;decide +kernel)
        (by unfold T.has;decide +kernel)]
  decide +kernel

theorem first : Strip.Run 193 5202 371 1187 3654 375 1176 10 14 3 :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,by decide,by decide⟩,by decide,by decide,by decide⟩

theorem second : Strip.Run 193 5202 727 1288 3194 736 1276 7 16 4 :=
  ⟨⟨by decide,by decide,by decide,rfl,rfl,rfl,by decide,by decide⟩,by decide,by decide,by decide⟩

/-- The two inequalities already contradict one another on the displayed word. -/
theorem incompatible (g : ℚ → ℚ) (order : Monotone g ∨ Antitone g) :
    ¬ ∀ i : ℕ, lit 193 5202 (widths i) (widths (i+1)) →
      lit 193 5202 (widths (i+3)) (widths (i+4)) →
      g (F (widths (i+4)) (widths (i+3))) - g (F (widths (i+1)) (widths i)) ≤
        2*((193:ℚ)+1)*cost 193 9 (extra (i+1)) (extra (i+2)) (extra (i+3)) := by
  intro v
  rcases order with h|h
  · have u : g (F 1176 375) - g (F 1187 371) ≤ 2*((193:ℚ)+1)*cost 193 9 10 14 3 :=
      v 0 first.incoming first.outgoing
    norm_num [cost] at u
    linarith only [u,h rise.le]
  · have u : g (F 1276 736) - g (F 1288 727) ≤ 2*((193:ℚ)+1)*cost 193 9 7 16 4 :=
      v 6 second.incoming second.outgoing
    norm_num [cost] at u
    linarith only [u,h fall.le]

/-- This rules out any monotone relabelling of these prices, including
rounding in either order. The obstruction uses only the transfer inequality. -/
theorem obstruction (g : ℚ → ℚ) (order : Monotone g ∨ Antitone g) :
    ¬ Strip.Valid 193 5202 (fun x z => g (F x z)) := by
  intro v
  rcases order with h|h
  · have u := v.move first
    norm_num [cost] at u
    linarith only [u,h rise.le]
  · have u := v.move second
    norm_num [cost] at u
    linarith only [u,h fall.le]

end E612.Odd.Cross.Strip.Mesh.Jump
