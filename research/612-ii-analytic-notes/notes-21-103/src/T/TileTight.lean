import TileIndex
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}
variable {p q w k j h s v x y z P Q R S N : Int}

theorem flipTip (v : tip r d b c e q p w) : tip r d e c b q w p := by
  refine ⟨mirror v.1,?_⟩
  intro x y a u t
  have := v.2 y x (mirror a) t u
  omega

def wing (r s : Int) := s+up (r+4) (12/s)
def special (r p w : Int) :=
  tip r (9*(3*r-1)) (r+16) (25*r-28) (r+16) 13 p w

theorem sample (a : 141≤r) :
    valid (9*(3*r-1)) (r+16) (25*r-28) (r+16) 13 := by
  unfold valid rangeW;omega

theorem wingTip (a : 141≤r) (lo : 1≤s) (hi : s≤12) :
    special r (13-s) (wing r s) ∧ 13<wing r s := by
  let j:=12/s
  let W:=wing r s
  have j0 : 1≤j := (downIff lo).mpr (by omega)
  have u : s*j≤12 := (down lo 12).1
  have j1 : j≤12 := by
    have := Int.mul_nonneg (show 0≤s-1 by omega) (show 0≤j by omega)
    grind
  have l : r+4=light r (9*(3*r-1)) 13 := by unfold light;omega
  have x : 13≤up (r+4) j := by
    by_cases b : up (r+4) j≤12
    · have := (upIff j0).mp b;omega
    omega
  have z : up (r+4) j≤r+4 := by
    have m := Int.mul_nonneg (show 0≤j-1 by omega) (show 0≤r+4 by omega)
    apply (upIff j0).mpr
    grind
  have z1 : W=s+up (r+4) j := rfl
  have first : 13<W := by omega
  refine ⟨⟨?_,?_⟩,first⟩
  · apply (side (by omega : 2≤r) (sample a)).mpr
    refine ⟨⟨by omega,by unfold rangeW;omega⟩,⟨by omega,by unfold rangeW;omega⟩,Or.inr ⟨j,?_⟩⟩
    apply (remap (sample a).2.2.2.2 (sample a).2.1.1 (sample a).2.2.2.1).mpr
    rw [←l]
    change slot (r+4) (r+16) (r+16) 13 j (13-s) W
    have := Int.mul_nonneg (show 0≤j by omega) (show 0≤W-13 by omega)
    have g := (upRange j0 (r+4)).2
    refine ⟨j0,by omega,by grind,by omega,?_⟩
    rw [show 13-s+W-13=up (r+4) j by omega];exact g
  intro i k p i0 k0
  obtain ⟨_,_,n,hn,_,o,_,f⟩ := coords (by omega : 2≤r) (sample a) l (by omega) p
  have b : s*n≤12 := by
    have := Int.mul_nonneg (show 0≤n by omega) (show 0≤13-s-i by omega)
    grind
  have b1 : n≤j := (downIff lo).mpr b
  have g : 0≤i+k-13 := by
    have h := Int.lt_of_mul_lt_mul_left (Int.lt_of_lt_of_le (show n*0<r+4 by omega) f)
      (show 0≤n by omega)
    omega
  have v := Int.mul_le_mul_of_nonneg_right b1 g
  have m := (upIff j0).mpr (Int.le_trans f v)
  change k≤W at k0
  change i=13-s ∧ k=W
  omega

theorem middleTip (a : 141≤r) : special r 13 13 := by
  let j:=up (r+4) 13
  have l : r+4=light r (9*(3*r-1)) 13 := by unfold light;omega
  have e : 13*(j-1)<r+4 ∧ r+4≤13*j := upRange (by decide) _
  constructor
  · apply (side (by omega : 2≤r) (sample a)).mpr
    refine ⟨⟨by omega,by unfold rangeW;omega⟩,⟨by omega,by unfold rangeW;omega⟩,Or.inr ⟨j,?_⟩⟩
    apply (remap (sample a).2.2.2.2 (sample a).2.1.1 (sample a).2.2.2.1).mpr
    rw [←l];unfold slot;omega
  intro i k p i0 k0
  obtain ⟨_,_,n,hn,_,o,b,f⟩ := coords (by omega : 2≤r) (sample a) l (by omega) p
  by_cases z : i=13 ∧ k=13
  · exact z
  have u : n≤12 := by
    by_cases s : i=13
    · have := Int.mul_nonneg (show 0≤n by omega) (show 0≤12-k by omega)
      grind
    have := Int.mul_nonneg (show 0≤n by omega) (show 0≤12-i by omega)
    grind
  have m := Int.mul_le_mul_of_nonneg_left (show i+k-13≤12 by omega) (show 0≤n by omega)
  omega

theorem sharp (a : 141≤r) (v : 0≤x) (z : x<25) :
    ∃ p w, special r p w ∧ code r (9*(3*r-1)) (r+16) (r+16) 13 p w=x := by
  have l : light r (9*(3*r-1)) 13=r+4 := by unfold light;omega
  have m : dip (r+4) (r+16) 13=12 := by unfold dip;omega
  by_cases b : x<12
  · have h := wingTip a (show 1≤x+1 by omega) (by omega)
    refine ⟨_,_,h.1,?_⟩
    unfold code;rw [l];unfold label;split <;> omega
  by_cases y : x<24
  · have h := wingTip a (show 1≤x-11 by omega) (by omega)
    refine ⟨_,_,flipTip h.1,?_⟩
    unfold code;rw [l];unfold label;split <;> omega
  refine ⟨_,_,middleTip a,?_⟩
  have n : 1≤limit (r+4) (r+16) (r+16) 13 := (downIff (by decide : (0:Int)<13)).mpr (by omega)
  have w0 := (upIff (x:=r+4-(r+16)) (v:=0) n).mpr (by omega)
  unfold code;rw [l];unfold label spare;split <;> omega
end E612.Fold
