import CliffMeter
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}

def Touch (r b x h : Int) :=
  25*(h+1000*b)≤50000*r*25-114*x ∨ 27*(h+1000*b)≤1184000*r-70*x ∨
    h+1000*b≤27000*r

theorem early (v : Shift r b) (hx : x≤3751*r) (e : Touch r b x h) :
    1000*h+fee r b x+mass r b x ≤40100000*r+fee r b (8500*r) := by
  rw [feeEarly v hx,massEarly v hx,feeFull v]
  unfold Shift at v;unfold Touch at e
  have n : low r b x ≤ (810+733+725)*r+(72+75+86)*b := by unfold low run;omega
  have k : x≤1604*r-66*b → low r b x ≤810*r+72*b := by unfold low run;omega
  have kk : 1530*r≤x → low r b x ≤810*r+72*b+x-1530*r := by unfold low run;omega
  unfold run stop clip
  omega

theorem middle (v : Shift r b) (hx : 3751*r≤x) (ex : x≤5251*r)
    (e : Touch r b x h) : 1000*h+fee r b x+mass r b x ≤ 40100000*r+fee r b (8500*r) := by
  rw [feeLate v hx,massLate v hx,feeFull v]
  unfold Shift at v;unfold Touch at e
  have vg : gap r b≤4431*r+22*b ∧ gap r b≤4419*r-141*b ∧ 4013*r-145*b≤gap r b := by unfold gap;omega
  have c1 : 5251*r≤stop r b ∧ stop r b≤clip r b := by unfold stop clip;omega
  have c2 : stop r b≥5379*r-132*b ∧ (clip r b=7921*r-308*b ∨ clip r b=8500*r ∧ 8500*r≤7921*r-308*b) := by
    unfold clip stop;omega
  unfold run
  omega

theorem late (v : Shift r b) (hx : 5251*r≤x) (ex : x≤8500*r)
    (e : Touch r b x h) : 1000*h+fee r b x+mass r b x ≤40100000*r+fee r b (8500*r) := by
  have i : 3751*r≤x := by unfold Shift at v;omega
  have j : mass r b x=mass r b (8500*r) := by
    rw [massLate v i,massFull v];unfold run gap;unfold Shift at v;omega
  rw [j,massFull v,feeLate v i,feeFull v]
  unfold Shift at v;unfold Touch at e
  unfold run stop gap clip
  omega

theorem peak (v : Shift r b) (hx : x≤8500*r) (e : Touch r b x h) :
    1000*h+fee r b x+mass r b x ≤40100000*r+fee r b (8500*r) := by
  by_cases a : x≤3751*r
  · exact early v a e
  by_cases c : x≤5251*r
  · exact middle v (by omega) c e
  exact late v (by omega) hx e
end E612.Cliff
