import IvyGlobal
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

def integral (d c x : Int) := (x+c)/d

theorem monotoneFloor (h : 0<d) (v : x≤y) :
    integral d c x ≤ integral d c y := by
  have := floorBudget (a:=x+c) (b:=y+c) (c:=0) h (by rw [Int.mul_zero];omega)
  unfold integral;omega

theorem shifted (h : 0<d) :
    integral d c (x+d*b) = integral d c x + b := by
  have u:=floorBudget (a:=x+d*b+c) (b:=x+c) (c:=b) h (by omega)
  have v:=floorBudget (a:=x+c) (b:=x+d*b+c) (c:=-b) h (by grind)
  unfold integral;omega

def charge (w : Nat → Pt) (lev : Nat → Int) (M D0 V0 W0 d c : Int) (n l : Nat) :=
  integral d c (useAt w lev M D0 V0 W0 l) - integral d c (realAt w lev M V0 W0 n)

inductive Invoice (w : Nat → Pt) (lev : Nat → Int) (M D0 V0 W0 d c : Int) :
    Nat → Nat → Int → Prop where
| done {n l : Nat} : n≤l → mark w D0 n → mark w D0 l → ¬mark w D0 (l+1) →
    Covered w D0 n l → Invoice w lev M D0 V0 W0 d c n l 0
| addGap {n i j l : Nat} {b : Int} : n≤i → mark w D0 n → Covered w D0 n i →
    long w D0 i j → Invoice w lev M D0 V0 W0 d c j l b →
    Invoice w lev M D0 V0 W0 d c n l (charge w lev M D0 V0 W0 d c i j+b)

theorem roundLedger (d c : Int) (e : Ledger w lev M D0 V0 W0 n l b) :
    ∃ z, Invoice w lev M D0 V0 W0 d c n l z := by
  induction e with
  | done f a v p g => exact ⟨0,.done f a v p g⟩
  | addGap f a h g _ ih =>
    obtain ⟨j,m⟩:=ih;exact ⟨_,.addGap f a h g m⟩

theorem whole (g0 : Walk r t Q M D0 U0 V0 W0 w lev)
    (pos : 0<d) (g : Invoice w lev M D0 V0 W0 d c n l b) :
    integral d c (useAt w lev M D0 V0 W0 n) + b ≤ integral d c (realAt w lev M V0 W0 l) := by
  induction g with
  | done f a x v h =>
    rw [Int.add_zero]
    exact monotoneFloor pos (route g0 h f a x v (useReady _ _ _ _ _ _ _))
  | @addGap n i j l b f a h v _ ih =>
    have e : useAt w lev M D0 V0 W0 n ≤ realAt w lev M V0 W0 i :=
      route g0 h f a v.1 (v.2.2.2 _ (by omega) (by have :=v.2.2.1;omega))
        (useReady _ _ _ _ _ _ _)
    have :=monotoneFloor (c:=c) pos e
    unfold charge;omega
end E612.Ivy
