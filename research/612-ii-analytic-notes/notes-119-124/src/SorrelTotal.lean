import SorrelCore
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

theorem transport (ht : T=8 ∨ T=9) (hr : 16≤r) (pos : 0<n)
    (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=T*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) :
    retained T r n a u (margin0 T r)≤(3*(r:Rat)-1)*((HalfCore.total a 0 n:Rat)-T*r*n) :=
  balance ht hr pos pa pu ha hu tr cc (actual T r)

theorem uniform (ht : T=8 ∨ T=9) (hr : 26≤r) (pos : 0<n)
    (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=T*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) :
    ((r:Rat)-1/3)*net T r n a u+2*scaled (bottom T r)*blocks T r n a u≤
      (3*(r:Rat)-1)*((HalfCore.total a 0 n:Rat)-T*r*n) := by
  rw [←account T r (bottom T r) pos pa pu]
  exact balance ht (by omega) pos pa pu ha hu tr cc (floors ht hr)

theorem covered (ht : T=8 ∨ T=9) (hr : 26≤r) (pos : 0<n)
    (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=T*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u)
    (h : 0≤((r:Rat)-1/3)*net T r n a u+2*scaled (bottom T r)*blocks T r n a u) : T*r*n≤HalfCore.total a 0 n := by
  apply sign ht (by omega) pos pa pu ha hu tr cc (floors ht hr)
  rw [account T r (bottom T r) pos pa pu];exact h

theorem gains (T r : Int) (a u : Harbor.Seq) (n : Nat) : 0≤blocks T r n a u := by
  have d:=Cycle.le (f:=fun _=>0) (g:=first T r n a u) n (by intro i;unfold first;split <;>grind)
  rw [const] at d
  unfold blocks;grind

theorem noLoss (ht : T=8 ∨ T=9) (hr : 26≤r) (pos : 0<n)
    (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=T*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u)
    (h : 0≤net T r n a u) : T*r*n≤HalfCore.total a 0 n := by
  have k:=Rat.intCast_lt_intCast.mpr (positive ht hr)
  have b:=Rat.mul_nonneg (show 0≤scaled (bottom T r) by unfold scaled;grind) (gains T r a u n)
  have v:=Rat.mul_nonneg (show 0≤(r:Rat)-1/3 by have :=Rat.intCast_le_intCast.mpr hr;grind) h
  exact covered ht hr pos pa pu ha hu tr cc (by grind)

theorem necessary (ht : T=8 ∨ T=9) (hr : 26≤r) (pos : 0<n)
    (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=T*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u)
    (h : HalfCore.total a 0 n<T*r*n) :
    ((r:Rat)-1/3)*net T r n a u+2*scaled (bottom T r)*blocks T r n a u<0 := by
  apply Classical.byContradiction;intro j
  have :=covered ht hr pos pa pu ha hu tr cc (by grind)
  omega
end E612.Sorrel
