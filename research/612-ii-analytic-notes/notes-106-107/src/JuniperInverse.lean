import JuniperSafe
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
def lower (d α β l s c : Int) :=
  if 2*d+1≤c then 0 else
  if l=α then
    if -2*d≤c then β+max 0 (-c) else s+1
  else if l-α≤c then β else s+1

theorem invert {α β : Int} (e : 0≤d) (p : α≤l) (t : l-α≤2*d) (b : 1≤β) (z : 0≤i) (a : i≤u) :
    lower d α β l u c≤i ↔ Cedar.shift d α β l i≤c := by
  unfold lower Cedar.shift
  repeat' first | split | omega

def need (r t : Int) (X : Pt) (x c : Int) :=
  max (if X.k=2*r then x else 0)
      (lower (t*(3*r-1)) (base X.a X.k) (base x (2*r+1-X.k)) (left X) (slack X)
         (c-(2*X.k-1)*scale r t))

theorem posbase (e : 1≤x) : 1≤base x k := by
  unfold base
  split
  · omega
  rename_i l
  have :=Int.emod_nonneg (x-1) (show k-1≠0 by omega)
  omega

theorem nonneg (f : width r t x) : 0≤need r t X x c := by
  have :=f.1;unfold need;split <;> omega

theorem needIff (g : Good r t X) (f : width r t x) (z : 0≤i) (m : i≤slack X) :
    need r t X x c≤i ↔ (X.k=2*r → x≤i) ∧ load r t X x i≤c := by
  have e:=g.1;have :=g.2.1;have dg:=debris g
  have b:=posbase (k:=2*r+1-X.k) f.1
  unfold need load value
  rw [show ∀ a b : Int, max a b≤i ↔ a≤i ∧ b≤i by intros;omega,
    invert (by omega) (debris g).2.1 (by omega) b z m]
  split <;> omega

structure Triple (r t a : Int) (X : Pt) (b : Int) : Prop where
  good : Good r t X
  lw : width r t a
  rw : width r t b
  rule : a+X.a+b=t*(3*r-1)+X.u

theorem splitBudget (f : Triple r t a X b) :
    need r t X a p+need r t X b q≤slack X ↔
    ∃ i j, Tile r t a X b i j ∧ load r t X a i≤p ∧ load r t X b j≤q := by
  constructor
  · intro k
    have l:=nonneg (X:=X) (c:=p) f.lw;have e:=nonneg (X:=X) (c:=q) f.rw
    have v:=(needIff (c:=p) f.good f.lw l (by omega)).mp (Int.le_refl _)
    have w:=(needIff (c:=q) f.good f.rw e (by omega)).mp (Int.le_refl _)
    exact ⟨_,_,⟨f.good,f.lw,f.rw,f.rule,l,e,k,v.1,w.1⟩,v.2,w.2⟩
  rintro ⟨i,j,k,g,y⟩
  have :=(needIff f.good f.lw k.pos k.lhs.cap).mpr ⟨k.edgeL,g⟩
  have :=(needIff f.good f.rw k.endpos k.rhs.cap).mpr ⟨k.edgeR,y⟩
  have :=k.budget;omega

theorem rangeLoad (g : Face r t X a i) :
    0≤load r t X a i ∧ load r t X a i≤limit r t := by
  have u:=g.good.2.2.2.1;have v:=g.good.2.2.2.2.1
  have y:=walls g
  have :=Int.mul_le_mul_of_nonneg_right (show 1≤2*X.k-1 by omega)
     (show 0≤scale r t by omega)
  rw [Int.one_mul] at this
  have p:=Int.mul_le_mul_of_nonneg_right (show 2*X.k-1≤4*r-1 by omega)
     (show 0≤scale r t by omega)
  rw [Int.sub_mul (4*r),Int.one_mul] at p
  unfold limit load;omega
end E612.Juniper
