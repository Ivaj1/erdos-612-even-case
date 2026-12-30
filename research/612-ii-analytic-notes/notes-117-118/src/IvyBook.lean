import IvyRoute
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def realAt (w : Nat → Pt) (lev : Nat → Int) (M V0 W0 : Int) (i : Nat) :=
  lev i + worth w M V0 W0 i
def useAt (w : Nat → Pt) (lev : Nat → Int) (M D0 V0 W0 : Int) (i : Nat) :=
  if (w (i+2)).a≤D0 then min (realAt w lev M V0 W0 i) (lev (i+2) + V0*(D0+1))
  else realAt w lev M V0 W0 i

theorem useReady (w : Nat → Pt) (lev : Nat → Int) (M D0 V0 W0 : Int) (i : Nat) :
    ready w lev M D0 V0 W0 (useAt w lev M D0 V0 W0 i) i := by
  unfold ready atLeast useAt realAt mark;split <;> omega

def long (w : Nat → Pt) (D0 : Int) (n l : Nat) :=
    mark w D0 n ∧ mark w D0 l ∧ n+4≤l ∧
    ∀ j, n<j → j<l → ¬ mark w D0 j

def billGap (w : Nat → Pt) (lev : Nat → Int) (M D0 V0 W0 : Int) (n l : Nat) :=
  useAt w lev M D0 V0 W0 l - realAt w lev M V0 W0 n

inductive Ledger (w : Nat → Pt) (lev : Nat → Int) (M D0 V0 W0 : Int) :
    Nat → Nat → Int → Prop where
| done {n l : Nat} : n≤l → mark w D0 n → mark w D0 l → ¬mark w D0 (l+1) →
    Covered w D0 n l → Ledger w lev M D0 V0 W0 n l 0
| addGap {n i j l : Nat} {b : Int} : n≤i → mark w D0 n → Covered w D0 n i →
    long w D0 i j → Ledger w lev M D0 V0 W0 j l b →
    Ledger w lev M D0 V0 W0 n l (billGap w lev M D0 V0 W0 i j+b)

theorem jointBound (g0 : Walk r t Q M D0 U0 V0 W0 w lev)
    (g : Ledger w lev M D0 V0 W0 n l b) :
    useAt w lev M D0 V0 W0 n + b ≤ realAt w lev M V0 W0 l := by
  induction g with
  | done f a c d h =>
    rw [Int.add_zero]
    exact route g0 h f a c d (useReady _ _ _ _ _ _ _)
  | @addGap n i j l b f a h v _ ih =>
    have e : useAt w lev M D0 V0 W0 n ≤ realAt w lev M V0 W0 i :=
      route g0 h f a v.1 (v.2.2.2 _ (by omega) (by have :=v.2.2.1;omega))
        (useReady _ _ _ _ _ _ _)
    unfold billGap;omega

theorem earliest {p : Nat → Prop} (k : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, j<i → ¬p j := by
  obtain ⟨i,h⟩:=k
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases y : ∃ j, j<i ∧ p j
    · obtain ⟨j,e,g⟩:=y;exact ih j e g
    exact ⟨i,h,fun j e g=>y ⟨_,e,g⟩⟩
end E612.Ivy
