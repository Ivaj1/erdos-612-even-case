import WillowSpan
namespace E612.Willow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
variable {r N E X Y Z B D L u v f g h q j i n m : Int}

variable {K e cap y z : Int}
def dust (r y z q h : Int) := (2*q*r-y)*h-q*z
structure Flank (r e y z q h K : Int) : Prop where
  pq : 0<q
  big : q<h
  tight : e*h≤dust r y z q h
  loose : K*dust r y z q h≤(2*q*r-y+K*e)*h

theorem flank (pe : 0<e) (pk : 0<K) (l : 0<q) (t : e<2*q*r-y)
    (g : q<K) (m : K*(2*q*r-y)≤q*z) :
    Flank r e y z q (q*z/(2*q*r-y-e)+1) K := by
  let D:=2*q*r-y-e
  have pos : 0<D:=by unfold D;omega
  let h:=q*z/D+1
  have i : K≤h-1:=by
    have :=Int.mul_pos pk pe
    rw [show h-1=q*z/D by unfold h;omega]
    apply (Int.le_ediv_iff_mul_le pos).mpr;unfold D;grind
  have lb : (h-1)*D≤q*z:=(Int.le_ediv_iff_mul_le pos).mp (by unfold h;omega)
  have ub : q*z<h*D:=(Int.ediv_lt_iff_lt_mul pos).mp (show q*z/D<h by unfold h;omega)
  change Flank r e y z q h K
  refine ⟨l,by omega,?_,?_⟩
  · unfold dust;unfold D at ub;grind
  unfold dust;unfold D at lb
  have :=Int.mul_le_mul_of_nonneg_left lb (Int.le_of_lt pk)
  have :=Int.mul_le_mul_of_nonneg_right (show K≤h by omega) (show 0≤2*q*r-y by omega)
  have :=Int.mul_pos pk pe
  grind

theorem ends (a : Flank r e y z q h K) (b : Flank r e z y f g K)
    (p : 0<r) (w : 0<e) (t : 0<K) (c : y+z=26*r) (o : q+f=14) :
    13*det q h f g≤top q h f g ∧
    K*r*(top q h f g-13*det q h f g)≤(r+K*e)*det q h f g := by
  obtain ⟨l,m,x,a⟩:=a
  obtain ⟨i,j,v,b⟩:=b
  have i₁:=Int.mul_pos w (show 0<h by omega)
  have i₂:=Int.mul_pos w (show 0<g by omega)
  have e₁:=Int.mul_pos (show 0<g-f by omega) (show 0<dust r y z q h by omega)
  have e₂:=Int.mul_pos (show 0<h-q by omega) (show 0<dust r z y f g by omega)
  have id : (g-f)*dust r y z q h+(h-q)*dust r z y f g=
      2*r*(top q h f g-13*det q h f g) := by
    unfold dust top det
    rw [show f=14-q by omega,show y=26*r-z by omega];grind
  constructor
  · by_cases u : top q h f g<13*det q h f g
    · have :=Int.mul_pos p (show 0<13*det q h f g-top q h f g by omega);grind
    omega
  have sx : 0≤2*q*r-y+K*e := by
    have :=Int.mul_nonneg (Int.le_of_lt t) (Int.le_of_lt w)
    by_cases neg : 2*q*r-y+K*e<0
    · have :=Int.mul_nonneg (Int.le_of_lt t) (show 0≤dust r y z q h by omega)
      have :=Int.mul_pos (show 0< -(2*q*r-y+K*e) by omega) (show 0<h by omega);grind
    omega
  have sy : 0≤2*f*r-z+K*e := by
    by_cases neg : 2*f*r-z+K*e<0
    · have :=Int.mul_nonneg (Int.le_of_lt t) (show 0≤dust r z y f g by omega)
      have :=Int.mul_pos (show 0< -(2*f*r-z+K*e) by omega) (show 0<g by omega);grind
    omega
  have d₁ : (g-f)*h≤det q h f g:=by
    have :=Int.mul_pos i (show 0<h-q by omega);unfold det;grind
  have d₂ : (h-q)*g≤det q h f g:=by
    have :=Int.mul_pos l (show 0<g-f by omega);unfold det;grind
  have q₁:=Int.mul_le_mul_of_nonneg_left a (show 0≤g-f by omega)
  have q₂:=Int.mul_le_mul_of_nonneg_left b (show 0≤h-q by omega)
  have h₁:=Int.mul_le_mul_of_nonneg_left d₁ sx
  have h₂:=Int.mul_le_mul_of_nonneg_left d₂ sy
  have q₃:=congrArg (fun x=>K*x) id
  have q₄ : 2*q*r-y+K*e+(2*f*r-z+K*e)=2*(r+K*e) := by
    rw [show f=14-q by omega];grind
  have q₅:=congrArg (fun x=>x*det q h f g) q₄
  grind

theorem connector (s : Site N E B) (a : Flank r e y z q h K) (b : Flank r e z y f g K)
    (p : 0<r) (w : 0<e) (t : 0<K) (c : y+z=26*r) (o : q+f=14)
    (pay : pair s q h) (take : opposite s f g)
    (bound : 1000*(r+K*e)≤(cap-13000)*K*r) :
    Edge s cap q h f g := by
  obtain ⟨u,v⟩:=ends a b p w t c o
  refine ⟨a.pq,a.big,b.pq,b.big,pay,take,u,?_⟩
  have :=a.pq;have :=a.big;have :=b.pq;have :=b.big
  have z0 : 0≤det q h f g:=by
    have :=Int.mul_pos (show 0<h by omega) (show 0<g-f by omega)
    have :=Int.mul_pos (show 0<h-q by omega) b.pq;unfold det;grind
  have :=Int.mul_le_mul_of_nonneg_right bound z0
  by_cases j : cap*det q h f g<1000*top q h f g
  · have :=Int.mul_pos (Int.mul_pos t p) (show 0<1000*top q h f g-cap*det q h f g by omega)
    grind
  omega

end E612.Willow
