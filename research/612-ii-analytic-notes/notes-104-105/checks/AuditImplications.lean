import KnollLong
import BirchPack

/- Direct checks of the deductions used in notes CIV and CV.
   The last statement keeps the period and the deficit visible. -/
namespace E612.NoteChecks
open Large HalfCore Quoin Birch Briar
set_option maxHeartbeats 2500000

theorem noSeparable {r t : Int} (hr : 11 ≤ r) (ht : 6 ≤ t) (F G : Int → Int) :
    ¬ alternating r t (fun L x => F x - G L) := by
  intro h
  have b := Knoll.uniform hr ht h
  simp only [Knoll.bend, Knoll.skew] at b
  omega

theorem cap16 {M : Int} {n i k : Nat} {a u g : Seq}
    (f : Field 16 (9*(3*16-1)) M n a u g) (pos : 0 < k)
    (high : ∀ j, j < k → 0 < g (i+2*j+1))
    (loss : 0 < gain (oddAt u i) (evenAt u i) 0 k) :
    2*k+1 ≤ 27 :=
  Briar.sixteen (fieldFit f pos high) (by omega) loss

theorem cap12 {M : Int} {n i k : Nat} {a u g : Seq}
    (f : Field 12 (10*(3*12-1)) M n a u g) (pos : 0 < k)
    (high : ∀ j, j < k → 0 < g (i+2*j+1))
    (loss : 0 < gain (oddAt u i) (evenAt u i) 0 k) :
    2*k+1 ≤ 27 :=
  Briar.twelve (fieldFit f pos high) (by omega) loss

theorem repairLength {r t : Int} {n m : Nat} {v : Nat → Pt}
    (hr : 3 ≤ r) (ht : t ≤ r+2) (h : Pairs r t n v)
    (pos : 0 < m) (deficit : (m:Int) = r*t*n - area v n)
    (miss : ¬ ∃ i, Packed (mark r n v) i (i+n) m) :
    ∃ (a u : Seq), 0 < n*(n+1) ∧ per (n*(n+1)) a ∧ per (n*(n+1)) u ∧
      (∀ i, 1 ≤ a i ∧ a i ≤ 2*(t*(3*r-1))) ∧ (∀ i, 1 ≤ u i) ∧
      (∀ i, a i + a (i+1) + a (i+2) = t*(3*r-1) + u (i+1)) ∧
      Checks r a u ∧ total a 0 (n*(n+1)) + m ≤ r*t*↑(n*(n+1)) ∧
      total a 0 (n*(n+1)) < r*t*↑(n*(n+1)) := by
  obtain ⟨F, next⟩ := start (repeats h)
  have light : Light next m := by
    intro i
    by_cases b : jumpTo F i m ≤ i+n
    · exact False.elim (miss ⟨i, doable next (by intro i j l; unfold mark at l; omega) b (by omega)⟩)
    omega
  obtain ⟨perM, nn, sumM, coverM⟩ := separate next light
  let e : Int := n+1
  have he : 0 < e := by unfold e; omega
  let b := trim r t v (mass F m) e
  obtain ⟨pb, nb, costB⟩ := canTrim h perM nn he
  have slots : Slots r v b e := covered h hr nb he (allSlots h coverM)
  have cap : ∀ i, b i ≤ (2*(t*(3*r-1))-(v i).a)*e := fun i => Int.min_le_right _ _
  have budget := repeatBudget he pb nb cap
  have pair := spin h he
  have funds := allocate hr ht pair budget.nn (levels he slots)
  have price := scale h he pb
  have period : n*e.toNat = n*(n+1) := by rw [show e.toNat = n+1 by unfold e; omega]
  rw [period] at budget pair price
  obtain ⟨p, added⟩ := build pair budget
  have complete := (iffPaid pair budget added).mpr funds
  have cyc := periodic pair budget added
  have good (i : Nat) := (added.up i).fresh
  refine ⟨fun i => (p i).a, fun i => (p i).u, pair.pos,
    fun i => congrArg Pt.a (cyc i), fun i => congrArg Pt.u (cyc i),
    fun i => ⟨(good i).1,(good i).2.1⟩, fun i => (good i).2.2.1,
    fun i => (complete i).2.1, ?_, ?_⟩
  · intro j
    exact ⟨_,(good (j+1)).2.2.2.2.2.1, (good (j+1)).2.2.2.2.2.2,
      (good (j+1)).2.2.2.2.1,(complete j).2.2⟩
  · have cycCost : per (n*(n+1)) (cost v (roundAt b e)) := by
      intro i
      unfold cost
      rw [pair.pv, budget.pa]
    rw [show (fun i => (p i).a) = (fun i => cost v (roundAt b e) (i+1)) from funext added.width,
        Large.shift, around cycCost]
    have eq : e * area v n + (m:Int)*n + m = r*t*↑(n*(n+1)) := by
      rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one, deficit]
      unfold e
      grind
    rw [price]
    omega

#print axioms noSeparable
#print axioms cap16
#print axioms cap12
#print axioms repairLength
end E612.NoteChecks
