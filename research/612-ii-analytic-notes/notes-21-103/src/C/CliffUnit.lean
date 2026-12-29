import CliffPeak
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}

theorem leftUnit (v : Shift r b) (h : Head r b x s t) (u : 0≤s) :
    (fee r b (x+1)-fee r b x)*s≤t ∧ 0≤fee r b (x+1)-fee r b x ∧ fee r b (x+1)-fee r b x≤2420 := by
  by_cases a : x<3751*r
  · rw [feeEarly v (by omega),feeEarly v (by omega)]
    unfold run; unfold Shift at v
    have e : let z:=2420*min (x+1) (1530*r)+1630*(min (x+1) (2940*r)-min (x+1) (1530*r))+840*(x+1-min (x+1) (2940*r))-
        (2420*min x (1530*r)+1630*(min x (2940*r)-min x (1530*r))+840*(x-min x (2940*r)))
      (z=2420 ∧ 2420*s≤t) ∨ (z=1630 ∧ 1630*s≤t) ∨ (z=840 ∧ 840*s≤t) := by
        unfold Head at h;dsimp;omega
    rcases e with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    all_goals rw [e];omega
  have e : let z:=fee r b (x+1)-fee r b x
           (z=1960 ∧ 1960*s≤t) ∨ (z=1100 ∧ 1100*s≤t) ∨ (z=50 ∧ 50*s≤t) ∨
           (z=1000 ∧ 1000*s≤t) ∨ (z=0 ∧ 0≤t) := by
    rw [feeLate v (by omega),feeLate v (by omega)]
    unfold run clip stop; unfold Head at h;unfold Shift at v
    dsimp;omega
  rcases e with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  all_goals rw [e];omega

theorem rightUnit (v : Shift r b) :
    let z:=mass r b (x+1)-mass r b x
    0≤z ∧ z≤2685 ∧ (Picks r b x → z=2685) ∧ (Outer r b x → 2320≤z) := by
  by_cases a : x<3751*r
  · rw [massEarly v (by omega),massEarly v (by omega)]
    unfold low run Picks Outer;unfold Shift at v;dsimp;omega
  rw [massLate v (by omega),massLate v (by omega)]
  unfold run Picks Outer gap;unfold Shift at v;dsimp;omega

end E612.Cliff
