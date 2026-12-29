import BroadSide
namespace E612.Large.Broad
set_option maxHeartbeats 5200000
set_option linter.unusedVariables false
variable {r τ n P p H C e x B i j m w U D q a b : Int}

def middle (r τ n P p H C : Int) := τ*(3*r-1)+p-2*H-(n*P+C)

theorem space (s : Data r τ n P p H C e) :
    n*(P-2)≤n*P+C ∧ n*P+C≤n*(P+13) ∧ 1≤n*P+C ∧
    H+(n*P+C)≤4*n*p ∧ 4*n*p≤r*P := by
  have := bounds s;have := s.seam
  have := Int.mul_nonneg (show 0≤n by omega) (show 0≤4*p-P-9 by omega)
  have := Int.mul_nonneg (show 0≤n-1 by omega) (show 0≤P-2 by omega)
  have := Int.mul_nonneg (show 0≤r-4*n by omega) (show 0≤P by omega)
  have := Int.mul_nonneg (show 0≤4*n by omega) (show 0≤P-p by omega)
  grind

theorem clearance (hr : 7≤r) (s : Data r τ n P p H C e) (d : P-2≤D) :
    1≤middle r τ n P p H C ∧ middle r τ n P p H C≤2*(τ*(3*r-1)) ∧
    middle r τ n P p H C≤(2*r-4*n)*(p+D) := by
  have := bounds s;have := s.seam;have := s.rem;have := s.rangeE
  have := s.rank;have := s.count;have := space s;have := largeD s
  have := Int.mul_nonneg (show 0≤2*r-4*n-1 by omega) (show 0≤4*p-P-9 by omega)
  have := Int.mul_nonneg (show 0≤2*r+3-16*n by omega) (show 0≤P by omega)
  have := Int.mul_nonneg (show 0≤2*r-4*n by omega) (show 0≤D-P+2 by omega)
  have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤P by omega)
  unfold middle;grind

theorem core (hr : 7≤r) (s : Data r τ n P p H C e) (d : P-2≤D)
    (l : D≤w) (u : w≤n*P+C) :
    Walk r τ (H+w) (H+(n*P+C)-w) (H+(w-D)) (H+(n*P+C)-(w-D)) (3*p-3*τ+D) := by
  let x := H+w
  let L := H+(n*P+C)-w
  let R := H+(w-D)
  let z := H+(n*P+C)-(w-D)
  let y := middle r τ n P p H C
  have b := bounds s;have j := space s;have := s.seam;have := largeD s
  have hx : 1≤x := by unfold x;omega
  have hz : 1≤z := by unfold z;omega
  have hp : 1≤p := by omega
  have nx := count hx hp (show x≤4*n*p by unfold x;omega)
  have nz := count hz hp (show z≤4*n*p by unfold z;omega)
  obtain ⟨hy,by0,by1⟩ := clearance hr s d
  have hq : 1≤p+D := by omega
  have ny : num y (p+D)≤2*r-4*n := count hy hq by1
  have fx : Good r τ ⟨x,p,num x p⟩ := basic hx hp (by unfold x;omega) (by omega)
  have fz : Good r τ ⟨z,p,num z p⟩ := basic hz hp (by unfold z;omega) (by omega)
  have fy : Good r τ ⟨y,p+D,num y (p+D)⟩ := basic hy hq by0 (by omega)
  have ux : Port r τ x L ⟨x,p,num x p⟩ := ⟨rfl,fx,.inl (by simp only;omega)⟩
  have uz : Port r τ z R ⟨z,p,num z p⟩ := ⟨rfl,fz,.inl (by simp only;omega)⟩
  refine ⟨_,_,ux,uz,?_⟩
  intro A B ha hb
  have xy : num x p + num y (p+D) ≤ 2*r := by omega
  have zy : num z p + num y (p+D) ≤ 2*r := by omega
  have a1 := exactEdge fx ha.2.1 fy (ux.bond ha) xy (by
    rw [ha.1];change L+x+y=τ*(3*r-1)+p;unfold x L y middle;omega)
  have a2 := exactEdge fy fx fz (by rw [Int.add_comm]; exact xy) (by rw [Int.add_comm];exact zy) (by
    change x+y+z=τ*(3*r-1)+(p+D);unfold x y z middle;omega)
  have a3 := exactEdge fz fy hb.2.1 zy (uz.bond hb) (by
    rw [hb.1];change y+z+R=τ*(3*r-1)+p;unfold y z R middle;omega)
  rw [show 3*p-3*τ+D=p-τ+(p+D-τ)+(p-τ) by omega]
  exact ((Segment.one a1).join (.one a2)).join (.one a3)
end E612.Large.Broad
