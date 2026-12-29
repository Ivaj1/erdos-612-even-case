import TileRound
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}
variable {p q w k j h s v x y z P Q R S N : Int}

def count (l b e q N : Int) :=
  dip l e q+dip l b q+radius l b e q N+1

theorem width (h : 0<N) (u : N=limit l b e q) (hq : 1≤q)
    (z : 0<radius l b e q N) :
    count l b e q N≤q := by
  let g := radius l b e q N
  have gg : g=up l N-q-spare l e N-spare l b N := by
    unfold g radius;unfold radius at z;omega
  have gn : 1≤g := z
  have b1 := (upIff (x:=l-b) (v:=spare l b N) h).mp (by unfold spare;omega)
  have e1 := (upIff (x:=l-e) (v:=spare l e N) h).mp (by unfold spare;omega)
  have n1 : 0≤N*spare l b N := Int.mul_nonneg (by omega) (by unfold spare;omega)
  have n2 : 0≤N*spare l e N := Int.mul_nonneg (by omega) (by unfold spare;omega)
  have k1 : dip l b q≤b-l+N*spare l b N := by unfold dip;omega
  have k2 : dip l e q≤e-l+N*spare l e N := by unfold dip;omega
  have x : b+e-l<q*(N+1) := by rw [u];exact (down hq _).2
  have y := (upRange h l).1
  have v := Int.mul_nonneg (show 0≤N-1 by omega) (show 0≤g-1 by omega)
  have m := congrArg (fun z=>N*z) gg
  rw [Int.mul_sub,Int.mul_sub,Int.mul_sub] at m
  rw [Int.mul_sub,Int.mul_one] at y
  rw [Int.mul_add,Int.mul_one,Int.mul_comm q N] at x
  rw [Int.mul_sub,Int.mul_one,Int.sub_mul,Int.one_mul] at v
  change dip l e q+dip l b q+g+1≤q
  omega

theorem size (h : 0<N) (u : N=limit l b e q) (hq : 1≤q) :
    count l b e q N≤2*q-1 := by
  by_cases s : 0<radius l b e q N
  · have := width h u hq s;omega
  unfold count dip;omega

def active (r d b c e q p w : Int) := Local r d (edge b c e p q w)
def tip (r d b c e q p w : Int) :=
  active r d b c e q p w ∧ ∀ i k,
    active r d b c e q i k → i≤p → k≤w → i=p ∧ k=w

theorem leastTip (a : active r d b c e q p w) :
    ∃ i k, tip r d b c e q i k ∧ i≤p ∧ k≤w := by
  have ex : ∃ u, ∃ i k, active r d b c e q i k ∧ i≤p ∧ k≤w ∧ i+k=u := ⟨_,p,w,a,by omega,by omega,rfl⟩
  let M := fun u => ∃ i k, active r d b c e q i k ∧ i≤p ∧ k≤w ∧ i+k=u
  have lo (u : Int) (s : M u) : 2-b-e+2*q≤u := by
    obtain ⟨i,k,g,_,_,z⟩ := s
    have x := g.a0.1;have y := g.f0.1
    simp only [edge] at x y;omega
  obtain ⟨u,t⟩ := ex
  have z := lo u t
  obtain ⟨_,⟨i,k,g,i0,k0,rfl⟩,m⟩ := minimum M _ lo u (u-(2-b-e+2*q)).toNat t (by omega)
  refine ⟨i,k,⟨g,?_⟩,i0,k0⟩
  intro x y h v w
  have := m (x+y) ⟨x,y,h,by omega,by omega,rfl⟩
  omega

theorem highTip (hr : 2≤r) (y : valid d b c e q)
    (s : light r d q≤0) (u : tip r d b c e q p w) :
    p=max 1 (q+1-e) ∧ w=max 1 (q+1-b) := by
  obtain ⟨⟨v,x⟩,⟨k,z⟩,_⟩ := (side hr y).mp u.1
  unfold rangeW at x z
  have h := u.2 (max 1 (q+1-e)) (max 1 (q+1-b))
    ((side hr y).mpr ⟨⟨by omega,by unfold rangeW;omega⟩,⟨by omega,by unfold rangeW;omega⟩,Or.inl s⟩)
    (by omega) (by omega)
  omega

theorem coords (hr : 2≤r) (y : valid d b c e q)
    (h : l=light r d q) (s : 0<l) (u : active r d b c e q p w) :
    okSide d e q p ∧ okSide d b q w ∧ ∃ j, slot l b e q j p w := by
  obtain ⟨v,x,a|⟨j,g⟩⟩ := (side hr y).mp u
  · omega
  rw [h];exact ⟨v,x,j,(remap y.2.2.2.2 y.2.1.1 y.2.2.2.1).mp g⟩

theorem slotTip (hr : 2≤r) (y : valid d b c e q)
    (h : l=light r d q) (s : 0<l) (u : tip r d b c e q p w)
    (n0 : N=limit l b e q) (hp : q≤p) (hw : q≤w) :
    q+spare l e N≤p ∧ q+spare l b N≤w ∧
    p+w=2*q+spare l e N+spare l b N+radius l b e q N := by
  obtain ⟨a,bw,j,step⟩ := coords hr y h s u.1
  have y1:= y.2.2.2.1; have y2:=y.2.1.1
  have full := fullLimit step y1 hp hw n0.symm
  have nn := full.1
  have f := full.2.1
  obtain ⟨x,v,z⟩ := (box nn f hp hw).mp full
  refine ⟨x,v,?_⟩
  let P:=q+spare l e N
  let S:=2*q+spare l e N+spare l b N+radius l b e q N
  let i:=max P (S-w)
  let k:=S-i
  have e1 : 0≤spare l e N := by unfold spare;omega
  have b1 : 0≤spare l b N := by unfold spare;omega
  have u1 : 0≤radius l b e q N := by unfold radius;omega
  have hi : q+spare l e N≤i ∧ i≤p ∧ q+spare l b N≤k ∧ k≤w ∧ i+k=S := by
    unfold k i P S;omega
  have v1 := (box nn f (p:=i) (w:=k) (by omega) (by omega)).mpr ⟨hi.1,hi.2.2.1,by unfold S at hi;omega⟩
  have a0 := a.2.2;have b0 := bw.2.2
  have := y.1.1;have := y.2.2.1.1
  have he : contact r d b c e i q k N := (remap y.2.2.2.2 y2 y1).mpr (h ▸ v1)
  have := u.2 i k ((side hr y).mpr
    ⟨⟨by omega,by unfold rangeW;omega⟩,⟨by omega,by unfold rangeW;omega⟩,Or.inr ⟨_,he⟩⟩)
      (by omega) (by omega)
  unfold S at hi; omega
end E612.Fold
