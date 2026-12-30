import IvyFourTen
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def pays4 (r t M D0 U0 V0 W0 : Int) :=
  ∀ {x a b z y f p q s v : Int}, Jump r t D0 x a b z y f p q s v →
    amount M V0 W0 x a + V0*(v-1) ≤
      3*U0*(q+y-t-t*r) + amount M V0 W0 y f

theorem payFour (g0 : Walk r t Q M D0 U0 V0 W0 w lev)
    (pay : pays4 r t M D0 U0 V0 W0)
    (h0 : long w D0 n (n+4)) :
    ready w lev M D0 V0 W0 (realAt w lev M V0 W0 n) (n+4) := by
  have j0:=jumpIn g0 h0;have s:=pay j0
  have v:=g0.form.v;have u:=g0.form.u
  have a : lev (n+4)=lev n+3*U0*((w (n+2)).u+(w (n+4)).a-t-t*r) := by
    rw [g0.add (n+3),sum3 g0];grind
  have b : realAt w lev M V0 W0 n + V0*((w (n+4)).u-1)≤
        lev (n+4)+worth w M V0 W0 (n+4) := by
    unfold realAt worth;rw [a]
    simp only [Nat.add_assoc,Nat.reduceAdd] at *;omega
  constructor
  · have :=Int.mul_nonneg (show 0≤V0 by omega)
      (show 0≤(w (n+4)).u-1 by have :=j0.extra;omega)
    unfold atLeast;omega
  intro h
  have k:=high g0.form (g0.check (n+4)) h0.2.1 h
  have :=(g0.check (n+3)).2.1;have :=(g0.check (n+4)).2.1;have :=j0.sides
  have :=(g0.good (n+4)).1;have :=(g0.good (n+6)).1
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  have d:=startTwo g0.form (g0.good (n+4)).1 h0.2.1 k (g0.good (n+5)).1
     (by omega) (v:=(w (n+4)).u) (by omega)
  unfold worth at b
  rw [sum2 g0 (n:=n+4)]
  simp only [Nat.add_assoc,Nat.reduceAdd] at *;omega

theorem shortBill (g0 : Walk r t Q M D0 U0 V0 W0 w lev)
    (pay : pays4 r t M D0 U0 V0 W0) (pos : 0<d)
    (h0 : long w D0 n (n+4)) :
    0≤charge w lev M D0 V0 W0 d c n (n+4) := by
  have j:=payFour g0 pay h0
  have y : realAt w lev M V0 W0 n ≤ useAt w lev M D0 V0 W0 (n+4) := by
    unfold ready atLeast mark realAt at j
    unfold useAt realAt
    split <;> grind
  have :=monotoneFloor (c:=c) pos y
  unfold charge;omega

theorem longer (g0 : Walk r t Q M D0 U0 V0 W0 w lev)
    (pay : pays4 r t M D0 U0 V0 W0) (pos : 0<d)
    (g : Invoice w lev M D0 V0 W0 d c n l b) (x0 : b<0) :
    ∃ i j, long w D0 i j ∧ i+5≤j ∧ charge w lev M D0 V0 W0 d c i j<0 := by
  induction g with
  | done => omega
  | @addGap m i j l b f a h v _ ih =>
    by_cases x : b<0
    · exact ih x
    by_cases t0 : i+4=j
    · subst j;have :=shortBill (c:=c) g0 pay pos v;omega
    exact ⟨i,j,v,by have :=v.2.2.1;omega,by omega⟩
end E612.Ivy
