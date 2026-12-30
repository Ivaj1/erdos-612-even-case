import OrielCover
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open HalfCore
open Harbor
variable {aa uu : HalfCore.Seq} {n : Nat}

theorem mean (hr : 320≤r) (s : Harbor.Word 9 r aa uu) (pa : per n aa) (pu : per n uu)
    (v : openSide r aa) : 9*r*n≤total aa 0 n := by
  have h:=Harbor.from_price (n:=n) s (covered hr s v) pa pu
  have integral (j m : Nat) : Cycle.sum m (fun i=>Harbor.widths aa (j+i))=(total aa j m:Rat) := by
    induction m with
    | zero => simp [Cycle.sum,total]
    | succ m ih =>
      rw [Cycle.succ,ih,join aa j m 1]
      simp only [total,Harbor.widths];grind
  have k:=integral 0 n
  simp only [Nat.zero_add] at k
  rw [k] at h
  exact Rat.intCast_le_intCast.mp (by grind)

theorem nine (hr : 320≤r) (pos : 0<n) (pa : per n aa) (pu : per n uu)
    (ha : ∀ i, 1≤aa i) (hu : ∀ i, 0<uu i)
    (tr : ∀ i, aa i+aa (i+1)+aa (i+2)=9*(3*r-1)+uu (i+1))
    (cc : Checks r aa uu) (v : openSide r aa) : 9*r*n≤total aa 0 n := by
  have s:=fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 9 r aa uu :=
    ⟨Or.inr (Or.inr rfl),by omega,ha,fun _=>hu _,fun i=>by have :=tr i;omega,s.pair⟩
  exact mean hr a0 pa pu v

theorem allWide (hr : 320≤r) (pos : 0<n) (pa : per n aa) (pu : per n uu)
    (ha : ∀ i, r-5≤aa i) (hu : ∀ i, 0<uu i)
    (tr : ∀ i, aa i+aa (i+1)+aa (i+2)=9*(3*r-1)+uu (i+1))
    (cc : Checks r aa uu) : 9*r*n≤total aa 0 n := by
  exact nine hr pos pa pu (fun i=>by have :=ha i;omega) hu tr cc
    (fun i _ _=>⟨ha _,ha _,ha _,ha _⟩)
end E612.Oriel
