import MyrtleCover
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open HalfCore
open Harbor
variable {aa uu : HalfCore.Seq} {n : Nat}

theorem mean (hr : 200≤r) (s : Harbor.Word 8 r aa uu) (pa : per n aa) (pu : per n uu)
    (v : openSide r aa uu) : 8*r*n≤total aa 0 n := by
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

theorem eight (hr : 200≤r) (pos : 0<n) (pa : per n aa) (pu : per n uu)
    (ha : ∀ i, 1≤aa i) (hu : ∀ i, 0<uu i)
    (tr : ∀ i, aa i+aa (i+1)+aa (i+2)=8*(3*r-1)+uu (i+1))
    (cc : Checks r aa uu) (v : openSide r aa uu) : 8*r*n≤total aa 0 n := by
  have s:=fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 8 r aa uu :=
    ⟨Or.inr (Or.inl rfl),by omega,ha,fun _=>hu _,fun i=>by have :=tr i;omega,s.pair⟩
  exact mean hr a0 pa pu v

theorem allWide (hr : 200≤r) (pos : 0<n) (pa : per n aa) (pu : per n uu)
    (ha : ∀ i, r-5≤aa i) (hu : ∀ i, 0<uu i)
    (tr : ∀ i, aa i+aa (i+1)+aa (i+2)=8*(3*r-1)+uu (i+1))
    (cc : Checks r aa uu) : 8*r*n≤total aa 0 n := by
  refine eight hr pos pa pu (fun i=>by have :=ha i;omega) hu tr cc ?_
  intro i h j;unfold special arm;have :=ha i;have :=ha (i+4);omega

theorem noOne (hr : 200≤r) (pos : 0<n) (pa : per n aa) (pu : per n uu)
    (ha : ∀ i, 1≤aa i) (hu : ∀ i, 2≤uu i)
    (tr : ∀ i, aa i+aa (i+1)+aa (i+2)=8*(3*r-1)+uu (i+1))
    (cc : Checks r aa uu) : 8*r*n≤total aa 0 n := by
  refine eight hr pos pa pu ha (fun i=>by have :=hu i;omega) tr cc ?_
  intro i h j;unfold special arm;have :=hu (i+1);have :=hu (i+3);omega

theorem obstruction (hr : 200≤r) (pos : 0<n) (pa : per n aa) (pu : per n uu)
    (ha : ∀ i, 1≤aa i) (hu : ∀ i, 0<uu i)
    (tr : ∀ i, aa i+aa (i+1)+aa (i+2)=8*(3*r-1)+uu (i+1))
    (cc : Checks r aa uu) (neg : total aa 0 n<8*r*n) :
    ∃i,mark 8 r aa i ∧ mark 8 r aa (i+3) ∧ special r aa uu i := by
  apply Classical.byContradiction;intro bad
  have :=eight hr pos pa pu ha hu tr cc (fun i h j d=>bad ⟨i,h,j,d⟩)
  omega
end E612.Myrtle
