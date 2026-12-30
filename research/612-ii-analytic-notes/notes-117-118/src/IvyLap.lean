import IvyRound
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

theorem oneLoop (c : Int) (g0 : Walk r t Q M D0 U0 V0 W0 w (Height a r t U0))
    (pa : per n a) (h : ∀ i, (w i).a=a i)
    (v : long w D0 m l) :
    ∃ b, Invoice w (Height a r t U0) M D0 V0 W0 (3*U0) c m (m+n) b ∧
      b≤total a 0 n-t*r*n := by
  obtain ⟨x,y,p,j⟩:=v
  have z:=j (m+1) (by omega) (by omega)
  have u:=j (m+2) (by omega) (by omega)
  have x0 : mark w D0 (m+n) := by
    unfold mark;rw [h,pa,←h];exact x
  have u0 : ¬mark w D0 (m+n+1) := by
    unfold mark;rw [show m+n+1=m+1+n by omega,h,pa,←h];exact z
  obtain ⟨_,g⟩:=splitAll (Height a r t U0) M V0 W0 (by omega) x x0 u0
  obtain ⟨b,invoice⟩:=roundLedger (3*U0) c g
  have s0 : 0<3*U0:=by have :=g0.form.u;omega
  have k:=whole g0 s0 invoice
  refine ⟨b,invoice,?_⟩
  have s : realAt w (Height a r t U0) M V0 W0 (m+n)=
      realAt w (Height a r t U0) M V0 W0 m+3*U0*(total a 0 n-t*r*n) := by
    unfold realAt
    have t0:=roll (r:=r) (t:=t) (U0:=U0) pa m 1
    have t1:=regular (M:=M) (V0:=V0) (W0:=W0) pa h m 1
    simp only [Nat.mul_one,Int.natCast_one,Int.one_mul] at t0 t1
    rw [t0,t1];omega
  unfold mark at u
  unfold useAt at k
  rw [ite_eq_right u,s,shifted s0] at k;omega

theorem debtLoop (d0 : Design r t Q M D0 U0 V0 W0)
    (g : Input r t n a u) (bad : total a 0 n<t*r*n) (hit : ∃ i, a i≤D0) :
    ∃ (w : Nat → Pt) (i j : Nat), (∀ k, (w k).a=a k) ∧
        Walk r t Q M D0 U0 V0 W0 w (Height a r t U0) ∧ long w D0 i j ∧
        ∀ c, ∃ b, Invoice w (Height a r t U0) M D0 V0 W0 (3*U0) c i (i+n) b ∧
          b≤total a 0 n-t*r*n ∧ b<0 := by
  obtain ⟨w,_,_,_,h,p,l,j⟩:=negative d0 g bad hit
  obtain ⟨i,k,y,_⟩:=charged l j
  refine ⟨w,i,k,h,p,y,?_⟩
  intro c
  obtain ⟨b,o,a0⟩:=oneLoop c p g.width h y
  exact ⟨_,o,a0,by omega⟩
end E612.Ivy
