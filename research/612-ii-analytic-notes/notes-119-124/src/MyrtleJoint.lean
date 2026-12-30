import MyrtleClosed
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open Harbor
open E612.Cycle
open scoped Classical
variable {a u : Harbor.Seq} {n : Nat}

noncomputable def runs (r : Int) (a u : Harbor.Seq) (n : Nat) := sum n (flag (change r a u))
noncomputable def units (r : Int) (a u : Harbor.Seq) (n : Nat) := sum n (flag (loose r a u))

theorem statement (hr : 200≤r) (s : Harbor.Word 8 r a u) (pos : 0<n) (pa : Period n a) (pu : Period n u) :
    (r:Rat)*(r-4)/198*runs r a u n-(r:Rat)*units r a u n≤
      (3*(r:Rat)-1)*(sum n (widths a)-(n:Rat)*8*r) := by
  have b:=universal s (applies hr s pos pa) pa pu
  have h:=Cycle.le n (noWaste hr pos pa u)
  have h0:=Rat.le_trans h b
  change sum n (fun i=>earn8 r a u i+adjust r a u (i+3)-adjust r a u i)≤_ at h0
  rw [sub,add,rotate (adjustPer r pa pu) 3] at h0
  unfold earn8 at h0
  rw [sub,mul,mul] at h0
  unfold runs units;grind

theorem joint (hr : 200≤r) (pos : 0<n) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=8*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) :
    (r:Rat)*(r-4)/198*runs r a u n-(r:Rat)*units r a u n≤
      (3*(r:Rat)-1)*((HalfCore.total a 0 n:Rat)-8*r*n) := by
  have s:=HalfCore.fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 8 r a u :=
    ⟨Or.inr (Or.inl rfl),by omega,ha,fun _=>hu _,fun i=>by have :=tr i;omega,s.pair⟩
  have h:=statement (n:=n) hr a0 pos pa pu
  have integral (j m : Nat) : Cycle.sum m (fun i=>Harbor.widths a (j+i))=(HalfCore.total a j m:Rat) := by
    induction m with
    | zero => simp [Cycle.sum,HalfCore.total]
    | succ m ih =>
      rw [Cycle.succ,ih,HalfCore.join a j m 1]
      simp only [HalfCore.total,Harbor.widths];grind
  have k:=integral 0 n
  simp only [Nat.zero_add] at k
  rw [k] at h
  grind

theorem average (hr : 200≤r) (pos : 0<n) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=8*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u)
    (bound : 198*units r a u n≤((r:Rat)-4)*runs r a u n) :
    8*r*n≤HalfCore.total a 0 n := by
  have h:=joint hr pos pa pu ha hu tr cc
  have p : 0<3*(r:Rat)-1 := by have :=Rat.intCast_le_intCast.mpr hr;grind
  have :=Rat.mul_le_mul_of_nonneg_left bound (show 0≤(r:Rat) by grind)
  have :=Rat.le_of_mul_le_mul_left (a:=0) (b:=(HalfCore.total a 0 n:Rat)-8*r*n) (by grind) p
  exact Rat.intCast_le_intCast.mp (by grind)
end E612.Myrtle
