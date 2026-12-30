import FernLoop
namespace E612.Fern
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable {aa uu : HalfCore.Seq}
theorem lapCost (hr : 16≤r) (g : Input r 9 n aa uu)
    (i k : Nat) (k0 : 1≤k)
    (ge : book r aa uu (Height aa r 9 (120*(2*r-1))) i ≤
      book r aa uu (Height aa r 9 (120*(2*r-1))) (i+n*k)) :
    9*r*n≤total aa 0 n := by
  unfold book at ge
  rw [roll g.width,show i+n*k+1=i+1+n*k by omega,
    periodMul g.width,periodMul g.width,periodMul g.delta] at ge
  by_cases b : 9*r*n≤total aa 0 n
  · exact b
  have j : 3*(120*(2*r-1))*(total aa 0 n-9*r*n)≤ -1 := by
    have :=Int.mul_le_mul_of_nonneg_left (show total aa 0 n-9*r*n≤ -1 by omega)
       (show 0≤3*(120*(2*r-1)) by omega)
    omega
  have :=Int.mul_le_mul_of_nonneg_left j (show 0≤(k:Int) by omega)
  omega

theorem repeated (hr : 16≤r) (g : Input r 9 n aa uu)
    (i : Nat) (h : 1≤i) (c : clearLane r aa i n) :
    9*r*n≤total aa 0 n := by
  have p:=straight (setup hr g) i n h c
  rw [show i+3*n=i+n*3 by omega] at p
  exact lapCost hr g i 3 (by decide) p

theorem transportAll (hr : 16≤r) (g : Input r 9 n aa uu)
    (i : Nat) (p : spot r aa i)
    (ok : ∀ a b, i≤a → b≤i+n → consecutive r aa a b → admits r aa uu a b) :
    9*r*n≤total aa 0 n := by
  have p0:=p.1
  have q : spot r aa (i+n) := by
    unfold spot
    rw [show i+n-1=i-1+n by omega,show i+n+1=i+1+n by omega,g.width,g.width,g.width]
    exact ⟨by omega,p.2⟩
  have s:=piece (setup hr g) i (i+n) p q (by omega) ok
  apply lapCost hr g i 1 (by decide)
  rwa [Nat.mul_one]

theorem intervals (hr : 16≤r) (g : Input r 9 n aa uu)
    (k : Nat) (v : short r k)
    (cover : ∀ i, ∃ j, i≤j ∧ j<i+3*k ∧ aa j≤r-6) :
    9*r*n≤total aa 0 n := by
  obtain ⟨j,j1,_,h⟩:=cover 2
  obtain ⟨i,_,_,p⟩:=nearby hr j j1 h
  refine transportAll hr g i p ?_
  intro a b _ _ c
  obtain ⟨l,x,y,z⟩:=cover (a+2)
  obtain ⟨o,v0,w0,p0⟩:=nearby hr l (by omega) z
  have ab:=c.2.2.1
  have bo : b≤o:=Nat.le_of_not_gt (fun f=>c.2.2.2 o (by omega) f p0)
  apply quick a b (by omega)
  unfold short at *;omega

theorem desert (hr : 16≤r) (g : Input r 9 n aa uu)
    (bad : total aa 0 n<9*r*n) :
    ∃ i, ∀ j, i≤j → j<i+3*((r+24)/64).toNat → r-5≤aa j := by
  by_cases ok : ∀ i, ∃ j, i≤j ∧ j<i+3*((r+24)/64).toNat ∧ aa j≤r-6
  · have t:=intervals hr g _ (by unfold short;omega) ok
    omega
  have b : ∃ i, ¬∃ j, i≤j ∧ j<i+3*((r+24)/64).toNat ∧ aa j≤r-6 :=
    Classical.byContradiction (fun b=> ok (fun i=>Classical.byContradiction
        (fun x=>b ⟨i,x⟩)))
  obtain ⟨i,j⟩:=b
  exact ⟨i,fun k h1 h2=> Int.le_of_not_gt (fun e=>j ⟨k,h1,h2,by omega⟩)⟩
end E612.Fern
