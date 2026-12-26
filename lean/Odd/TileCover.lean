import Odd.TileKey

/-! Deterministic tilting and coverage. Each source and destination lookup
is aligned in its own absolute coordinates. The start of the next cut is
the successor of this cut's last column. -/
namespace E612.Odd.Cross.Strip.Slab.Gully.Tile
set_option maxHeartbeats 3400000
variable {G : ℕ → ℕ → ℚ} {a p q w z l h n : ℕ} {c m : ℚ}

/-- The constant change in the intercept disappears from relative records. -/
theorem translated (G : ℕ → ℕ → ℚ) (c : ℚ) (z n : ℕ) (pos : q≤l+w) :
    Trace.Valid (fun i => dst G w q z (l+i)-c*((l+i:ℕ):ℚ)) n
      (query (fun x => G x z) c (l+w-q) n) := by
  apply (query_valid _ _ _ _).reuse
  intro i _
  unfold line dst
  rw [show l+(i+1)+w-q=l+w-q+(i+1) by omega,show l+i+w-q=l+w-q+i by omega]
  push_cast
  ring

def charge (G : ℕ → ℕ → ℚ) (p q w z l n : ℕ) (c : ℚ) :=
  changeAt G p q w l z + (query (fun x => G x z) c (l+w-q) n).high -
    (query (fun x => G x (z+p-q)) c l n).low

theorem charge_iff (lo : q≤l+w) (e : l≤h) :
    charge G p q w z l (h-l) c ≤ m ↔ Tilt G p q w z l h m c :=
  (Trace.tilt_iff e (query_valid (fun x => G x (z+p-q)) c l (h-l))
    (translated G c z (h-l) lo)).symm

/-- Find the longest legal run and prefer the first legal slope. -/
def chooseRun (G : ℕ → ℕ → ℚ) (a p q w z l h : ℕ) (m : ℚ) : ℕ × ℕ :=
  let ok := fun n i => charge G p q w z l n (slope a (15-i)) ≤ m
  let n := Nat.findGreatest (fun n => ∃ i ≤ 15, ok n i) (h-l)
  (n,15 - Nat.findGreatest (ok n) 15)

theorem run_ok (u : changeAt G p q w l z ≤ m)
    (a h : ℕ) :
    let r := chooseRun G a p q w z l h m
    r.1 ≤ h-l ∧ r.2 < 16 ∧ charge G p q w z l r.1 (slope a r.2) ≤ m ∧
      (∀ j, r.1 < j → j ≤ h-l → ∀ i, i ≤ 15 → m < charge G p q w z l j (slope a i)) := by
  let ok := fun n i => charge G p q w z l n (slope a (15-i)) ≤ m
  let can := fun n => ∃ i ≤ 15, ok n i
  let n := Nat.findGreatest can (h-l)
  have zero : can 0 := by
    refine ⟨0,by decide,?_⟩
    have base (f : ℕ → ℚ) (c : ℚ) (x : ℕ) : query f c x 0 = ⟨0,0,0⟩ := by rw [query,ite_eq_left rfl]
    simpa only [ok,charge,base,add_zero,sub_zero] using u
  obtain ⟨i,hi,e⟩ := show can n from Nat.findGreatest_spec (Nat.zero_le _) zero
  refine ⟨Nat.findGreatest_le _,Nat.lt_succ_of_le (Nat.sub_le _ _),Nat.findGreatest_spec hi e,?_⟩
  intro j hj hj' t ht
  apply lt_of_not_ge
  intro hbad
  apply Nat.findGreatest_is_greatest (P:=can) hj hj'
  exact ⟨15-t,Nat.sub_le _ _,by unfold ok;rw [show 15-(15-t)=t by omega];exact hbad⟩

def words (G : ℕ → ℕ → ℚ) (a p q w z : ℕ) (m : ℚ) (l h : ℕ) : List ℕ :=
  if l≤h then
    let r := chooseRun G a p q w z l h m
    (16*r.1+r.2)::words G a p q w z m (l+r.1+1) h
  else []
termination_by h+1-l
decreasing_by omega

theorem coverage (a : ℕ) {l : ℕ} (pos : q≤l+w)
    (pointwise : ∀ i, l ≤ i → i ≤ h → changeAt G p q w i z ≤ m) :
    Covers G p q w z m h l (decode a l (words G a p q w z m l h)) := by
  rw [words]
  split
  · rename_i e
    let r := chooseRun G a p q w z l h m
    obtain ⟨bound,lim,cost,_⟩ := run_ok (pointwise l le_rfl e) a h
    change r.1 ≤ h-l at bound
    change r.2 < 16 at lim
    change charge G p q w z l r.1 (slope a r.2) ≤ m at cost
    rw [decode]
    change Covers _ _ _ _ _ _ _ _ ((l+(16*r.1+r.2)/16, some (slope a ((16*r.1+r.2)%16)))::_)
    rw [show (16*r.1+r.2)/16=r.1 by omega,show (16*r.1+r.2)%16=r.2 by omega,Covers.eq_def]
    refine ⟨by omega,by omega,?_,?_⟩
    · apply (charge_iff pos (Nat.le_add_right l r.1)).mp
      simpa only [Nat.add_sub_cancel_left] using cost
    exact coverage a (l:=l+r.1+1) (by omega) (fun i u v => pointwise i (by omega) v)
  · rw [decode,Covers];omega
termination_by h+1-l
decreasing_by omega

end E612.Odd.Cross.Strip.Slab.Gully.Tile
