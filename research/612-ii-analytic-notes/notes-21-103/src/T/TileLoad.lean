import TileMirror
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}

variable {p q w k j h m : Int}

def light (r d q : Int) := d-(2*r-1)*q
def contact (r d b c e p q w j : Int) :=
  1≤j ∧ j≤2*r-1 ∧
  c≤(2*r-j)*q ∧
  c+b≤(2*r-j)*q+j*p ∧
  c+e≤(2*r-j)*q+j*w ∧
  light r d q≤j*(p+w-q)

theorem legal (hr : 2≤r) (hq : b+c+e=d+q) (hb : 1≤b) (he : 1≤e) :
    (∃ k, Boxes.Forms r b c e p q w k) ↔
      light r d q≤0 ∨ ∃ j, contact r d b c e p q w j := by
  constructor
  · rintro ⟨k,v⟩
    by_cases l : light r d q≤0
    · exact Or.inl l
    right
    have x : k<2*r := by
      have := v.cap
      by_cases y : k=2*r
      · have h := v.both;rw [y,Int.sub_self,Int.zero_mul] at h
        unfold light at l;grind
      omega
    refine ⟨2*r-k,by omega,by have := v.pos;omega,?_,?_,?_,?_⟩
    · rw [show 2*r-(2*r-k)=k by omega];exact v.base
    · rw [show 2*r-(2*r-k)=k by omega];exact v.left
    · rw [show 2*r-(2*r-k)=k by omega];exact v.right
    · have := v.both;unfold light;grind
  rintro (v|⟨j,i,s,a,u,z,o⟩)
  · unfold light at v
    refine ⟨2*r,?_,Int.le_refl _,?_,?_,?_,?_⟩ <;> grind
  refine ⟨2*r-j,by omega,by omega,a,?_,?_,?_⟩
  · rw [show 2*r-(2*r-j)=j by omega];exact u
  · rw [show 2*r-(2*r-j)=j by omega];exact z
  · unfold light at o;grind

theorem low (hr : 2≤r) (h : Local r d T)
    (l : 0<light r d (excess d T.b T.c T.e)) :
    let p:=excess d T.a T.b T.c
    let q:=excess d T.b T.c T.e
    let w:=excess d T.c T.e T.f
    q<p+w ∧ d≤(2*r-1)*(p+w) ∧
      2*r≥2 := by
  have y := (legal hr (q:=excess d T.b T.c T.e) (d:=d)
    (by unfold excess;omega) h.b0.1 h.e0.1).mp h.ok
  rcases y with u|⟨j,i,b,_,_,_,o⟩
  · omega
  dsimp only
  have g := Int.lt_of_mul_lt_mul_left
    (Int.lt_of_lt_of_le (show j*0<light r d (excess d T.b T.c T.e) by omega) o)
    (show 0≤j by omega)
  have z := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt g)
  unfold light at o
  grind

def edge (b c e p q w : Int) : Tile := ⟨e+p-q,b,c,e,b+w-q⟩
def valid (d b c e q : Int) :=
  rangeW d b ∧ rangeW d c ∧ rangeW d e ∧ 1≤q ∧ b+c+e=d+q
def okSide (d e q p : Int) := 1≤p ∧ rangeW d (e+p-q)

theorem side (hr : 2≤r) {b e q : Int} (v : valid d b c e q) :
    Local r d (edge b c e p q w) ↔
      okSide d e q p ∧ okSide d b q w ∧
      (light r d q≤0 ∨ ∃ j, contact r d b c e p q w j) := by
  obtain ⟨i,s,a,h,z⟩ := v
  rw [←legal hr z i.1 a.1]
  have x : excess d (e+p-q) b c=p := by unfold excess;omega
  have y : excess d b c e=q := by unfold excess;omega
  have f : excess d c e (b+w-q)=w := by unfold excess;omega
  constructor
  · rintro ⟨a0,_,_,_,f0,hp,_,hw,g⟩
    simp only [edge,x,y,f] at hp hw g
    exact ⟨⟨hp,a0⟩,⟨hw,f0⟩,g⟩
  rintro ⟨⟨l,u⟩,⟨m,k⟩,g⟩
  refine ⟨u,i,s,a,k,?_,?_,?_,?_⟩ <;> simp only [edge,x,y,f] <;> assumption
end E612.Fold
