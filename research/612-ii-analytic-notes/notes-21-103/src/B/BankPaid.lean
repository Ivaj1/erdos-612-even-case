import BankRoad
namespace E612.Bank
open Bridge Harbor Link Hill Reef
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int} {i n k : Nat} {a u : Harbor.Seq}

variable {C D M N : Int}

theorem carry (t : Road r upper A B C D M N) :
    F r C-F r A ≤360*M ∧ F r C-F r A+180*(T r C D-T r A B)≤360*M ∧
    (0<N → F r C-F r A+180*T r C D≤360*M) := by
  induction t with
  | stop => omega
  | move h s t ih =>
    obtain ⟨a,b,c⟩:=prices s.toStep h (ends t).1
    have := (ends t).2.2
    exact ⟨by omega,by omega,by intro l;omega⟩

theorem cash (hr : 16≤r) (hb : 1≤C) :
    (3*(r:Rat)-1)*7*(27*(r:Rat)-38-2*C-2*D) ≤180*Beam.reserve r D C := by
  have w := water (A:=D) hr hb
  have m := (Beam.money hr D C).2.2
  have := Rat.intCast_le_intCast.mpr hr
  by_cases v : 27*r-38-2*C-2*D≤0
  · have := Rat.mul_nonneg (show 0≤(3*(r:Rat)-1)*7 by grind)
      (Rat.intCast_le_intCast.mpr (show 0≤ -(27*r-38-2*C-2*D) by omega))
    grind
  have := Rat.mul_nonneg (show 0≤180*((r:Rat)-1)-8*7*(3*(r:Rat)-1) by grind)
    (Rat.intCast_le_intCast.mpr (show 0≤27*r-38-2*C-2*D by omega))
  grind

theorem finish (hr : 16≤r) (hc : 1≤C) (hd : 1≤D)
    (t : Road r upper A B C D M N) (z : 0<N) :
    (3*(r:Rat)-1)*((M:Rat)-3)+3*Beam.reserve r D C>((D:Rat)-C) := by
  have b := (carry t).2.2 z
  have w : D≤C := (ends t).2.1
  have j := finalF hr (by omega : 0≤D) w
  have f : F r A≤919*r := by unfold F;omega
  have c := cash (D:=D) hr hc
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr
    (show 60*4≤60*M+7*(27*r-38-2*C-2*D) by omega))
    (Rat.le_of_lt (positive hr))
  have := Rat.intCast_le_intCast.mpr w
  have := positive hr
  grind

theorem clearSide (s : Word 9 r a u) (cc : HalfCore.Checks r a u) (b : chooseMark r a i)
    (v : segment (chooseMark r a) i k) (d : Debt r a u i k) :
    ¬side upper a i k ∧ ¬side lower a i k := by
  obtain ⟨_,h,l⟩ := tight s b v d
  have z : 0<loss u i k := by
    by_cases q : 25*loss u i k≤quota r
    · have := cover s b v q;have := unrounded s d;grind
    unfold quota at q;omega
  unfold Beam.fundIn delta at h
  unfold Beam.fundOut delta at l
  constructor
  · intro ht
    have := finish s.hr (s.ha _) (s.ha _) (path s cc v ht) z
    grind
  intro ht
  have := finish s.hr (s.ha _) (s.ha _) (mirror (Q:=upper) (path s cc v ht)
    (fun x y g => g)) z
  grind

theorem signs (s : Word 9 r a u) (cc : HalfCore.Checks r a u) (b : chooseMark r a i)
    (v : segment (chooseMark r a) i k) (d : Debt r a u i k) :
    (∃ j, j≤k ∧ delta a (i+3*j)<0) ∧ (∃ j, j≤k ∧ 0<delta a (i+3*j)) := by
  obtain ⟨f,g⟩:=clearSide s cc b v d
  constructor
  · apply Classical.byContradiction
    intro e;apply f;intro j h
    have n := fun t => e ⟨j,h,t⟩
    have hn := Int.le_of_not_gt n;unfold delta at hn;unfold upper;omega
  apply Classical.byContradiction
  intro e;apply g;intro j h
  have n := fun t => e ⟨j,h,t⟩
  have hn := Int.le_of_not_gt n;unfold delta at hn;unfold lower;omega
end E612.Bank
