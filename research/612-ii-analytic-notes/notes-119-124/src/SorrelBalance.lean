import SorrelEnds
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

noncomputable def retained (T r : Int) (n : Nat) (a u : Harbor.Seq) (v : Charge) :=
  sum n (fun i=>scaled (due T r n a u v i))

theorem stepSum {v : Charge} (ht : T=8 ∨ T=9) (s : Word T r a u) (pos : 0<n)
    (pa : Period n a) (pu : Period n u) (lim : Allowed T r v) :
    retained T r n a u v≤(3*(r:Rat)-1)*(sum n (widths a)-(n:Rat)*T*r) := by
  have b:=universal s (valid ht s pos pa pu lim) pa pu
  have h:=Cycle.le n (award ht s pos pa pu v)
  have z:=Rat.le_trans h b
  have g : Period n (fun i=>scaled (route T r n a u i)) := by
    intro i;dsimp only;rw [routePer T r pa pu i]
  unfold ticket at z
  rw [sub,add,rotate g 3] at z
  unfold retained;grind

theorem balance {v : Charge} (ht : T=8 ∨ T=9) (hr : 16≤r) (pos : 0<n)
    (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=T*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (lim : Allowed T r v) :
    retained T r n a u v≤(3*(r:Rat)-1)*((HalfCore.total a 0 n:Rat)-T*r*n) := by
  have s:=HalfCore.fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word T r a u :=
    ⟨Or.inr ht,hr,ha,fun _=>hu _,fun i=>by have :=tr i;grind,s.pair⟩
  have h:=stepSum (n:=n) ht a0 pos pa pu lim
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


theorem actual (T r : Int) : Allowed T r (margin0 T r) := by unfold Allowed;intros;exact Int.le_refl _

theorem sign {v : Charge} (ht : T=8 ∨ T=9) (hr : 16≤r) (pos : 0<n)
    (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=T*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (lim : Allowed T r v)
    (h : 0≤retained T r n a u v) : T*r*n≤HalfCore.total a 0 n := by
  have j:=balance ht hr pos pa pu ha hu tr cc lim
  have p : 0<3*(r:Rat)-1 := by have :=Rat.intCast_le_intCast.mpr hr;grind
  have :=Rat.le_of_mul_le_mul_left (a:=0) (b:=(HalfCore.total a 0 n:Rat)-T*r*n) (by grind) p
  exact Rat.intCast_le_intCast.mp (by grind)
end E612.Sorrel
