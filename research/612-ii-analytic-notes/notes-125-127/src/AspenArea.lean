import AspenSort
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


theorem plain (a0 : 0≤x) (a1 : x≤y) (v : ∀j:Int,x≤j → j<y → rate r h j≤C) :
    area r h y-area r h x≤(y-x)*C := by
  have :=walk (fun j=>j*C-area r h j) a0 a1 (by
    intro j m n;have :=areaStep r h (show 0≤j by omega);have :=v j m n;grind)
  grind

theorem sub (hr : 0<r) (a0 : 0≤a) (a1 : a≤b)
    (v : ∀j:Int,a*r≤j → j<b*r → rate r h j≤C) :
    area r h (b*r)-area r h (a*r)≤(b-a)*C*r := by
  have :=plain (Int.mul_nonneg a0 (show 0≤r by omega))
    (Int.mul_le_mul_of_nonneg_right a1 (show 0≤r by omega)) v;grind

theorem sumOK (hr : 0<r) (xs : List Strip) (a0 : 0≤a) (a1 : a≤b)
    (v : ∀j:Int,a*r≤j → j<b*r → Saw r j (rate r h j) xs) :
    area r h (b*r)-area r h (a*r)≤weigh a b xs*r := by
  induction xs generalizing a b with
  | nil =>
    have :=sub (C:=0) (h:=h) hr a0 a1 (by intro j l d;exact ceilingOK [] (v j l d))
    rw [weigh];grind
  | cons t ts ih =>
    rw [weigh];split
    · rw [show a=b by omega];omega
    let x:=max a t.span.left
    let y:=min b t.span.right
    have lo : 0≤x ∧ a≤x ∧ y≤b := by unfold x y;omega
    have left : x*r=max (a*r) (t.span.left*r) := by
      unfold x
      rcases Int.le_total a t.span.left with j|j
      · have :=Int.mul_le_mul_of_nonneg_right j (show 0≤r by omega)
        rw [show max a t.span.left=t.span.left by omega];omega
      have :=Int.mul_le_mul_of_nonneg_right j (show 0≤r by omega)
      rw [show max a t.span.left=a by omega];omega
    have right : y*r=min (b*r) (t.span.right*r) := by
      unfold y
      rcases Int.le_total b t.span.right with j|j
      · have :=Int.mul_le_mul_of_nonneg_right j (show 0≤r by omega)
        rw [show min b t.span.right=b by omega];omega
      have :=Int.mul_le_mul_of_nonneg_right j (show 0≤r by omega)
      rw [show min b t.span.right=t.span.right by omega];omega
    have away (j : Int) (l : a*r≤j) (e : j<b*r) (w : j<x*r ∨ y*r≤j) :
        Saw r j (rate r h j) ts := by
      rcases sawCons.mp (v j l e) with ⟨i,m⟩|f
      · unfold Inside at i;omega
      exact f
    change _≤(if x<y then (y-x)*high (t::ts)+weigh a x ts+weigh y b ts else weigh a b ts)*r
    split
    · rename_i q
      have :=Int.mul_lt_mul_of_pos_right q hr
      have c:=ih (a:=a) (b:=x) a0 (by omega) (fun j l d=>away j l (by omega) (.inl d))
      have d:=ih (a:=y) (b:=b) (by omega) (by omega) (fun j l d=>away j (by omega) d (.inr l))
      have m:=sub (C:=high (t::ts)) (h:=h) hr lo.1 (show x≤y by omega)
        (fun j l d=>ceilingOK _ (v j (by omega) (by omega)))
      grind
    have :=Int.mul_le_mul_of_nonneg_right (show y≤x by omega) (show 0≤r by omega)
    exact ih a0 a1 (fun j l d=>away j l d (by omega))

theorem integral (hr : 200≤r) (z : b*r≤h) : area r h (56000*r)≤due b*r := by
  have :=sumOK (h:=h) (show 0<r by omega) (order b) (show 0≤(0:Int) by omega) (show (0:Int)≤56000 by omega)
    (fun _ l v=>exactInterval hr z (by omega) v)
  rw [Int.zero_mul,areaZero] at this;unfold due;omega

end E612.Aspen
