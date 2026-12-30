import IvyOriginal
namespace E612.Ivy
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q v h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {a u : HalfCore.Seq}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem point (g0 : Walk r t Q M D0 U0 V0 W0 w lev)
    (f : ∃ i, mark w D0 i) : ∃ i, mark w D0 i ∧ ¬mark w D0 (i+1) := by
  obtain ⟨i,p⟩:=f
  by_cases e : mark w D0 (i+1)
  · exact ⟨_,e,markApart g0 p e⟩
  exact ⟨_,p,e⟩

theorem turns (g0 : Walk r t Q M D0 U0 V0 W0 w (Height a r t U0))
    (pa : per n a) (h : ∀ i, (w i).a=a i)
    (f : ∃ i, mark w D0 i) (bad : total a 0 n<t*r*n) :
    ∃ i k b, Ledger w (Height a r t U0) M D0 V0 W0 i (i+n*k) b ∧ b<0 := by
  obtain ⟨i,p,v⟩:=point g0 f
  let e:=useAt w (Height a r t U0) M D0 V0 W0 i
  let x:=realAt w (Height a r t U0) M V0 W0 i
  let k:=(x-e+1).toNat
  have m : mark w D0 (i+n*k) :=by
    unfold mark at *
    rwa [h,periodMul pa,←h]
  have j : ¬mark w D0 (i+n*k+1) :=by
    unfold mark at *
    rwa [show i+n*k+1=i+1+n*k by omega,h,periodMul pa,←h]
  obtain ⟨b,d⟩:=splitAll (Height a r t U0) M V0 W0 (by omega) p m j
  have t0:=jointBound g0 d
  unfold realAt at t0
  rw [roll pa,regular pa h] at t0
  change e+b≤Height a r t U0 i+k*(3*U0*(total a 0 n-t*r*n))+worth w M V0 W0 i at t0
  have y : 3*U0*(total a 0 n-t*r*n)≤ -1:=by
    have :=Int.mul_le_mul_of_nonneg_left (show total a 0 n-t*r*n≤ -1 by omega)
        (show 0≤3*U0 by have :=g0.form.u;omega)
    have :=g0.form.u;grind
  have z:=Int.mul_le_mul_of_nonneg_left y (show (0:Int)≤k by omega)
  have z0 : x-e+1≤(k:Int):=by unfold k;omega
  rw [Int.mul_neg,Int.mul_one] at z
  unfold x realAt at z0
  exact ⟨i,k,b,d,by omega⟩
end E612.Ivy
