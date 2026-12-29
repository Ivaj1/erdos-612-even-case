import GulfJoin
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


structure Spec (r t n P b H C j K M : Int) : Prop where
  range : 1≤n ∧ 1≤H ∧ 1≤K ∧ K≤r ∧ 1≤b ∧ b≤M ∧ M<2*b ∧ M≤t*(3*r-1)
  route : M-b≤P+j ∧ 2*n*j≤C ∧ C<2*n*(j+1) ∧ C%2=0
  top : 2*H+2*n*P+C≤t*(3*r-1)
  edge : H+2*n*P+C≤K*M ∧ 2*H+2*n*P+C+P+j+K≤2*K*b
  center : t*(3*r-1)+M-2*H-2*n*P-C+2*(n-1)*(M-b)≤(2*r-K)*(b+P+j)

theorem splitCost (g : Spec r t n P b H C j K M)
    (a : x≤H+2*n*P+C) : ∃ p, b≤p ∧ p≤M ∧ x≤K*p ∧ (p=b ∨ K*p<x+K) := by
  have :=g.range;have :=g.edge
  by_cases f : x≤K*b
  · exact ⟨b,by omega⟩
  let p:= (x+K-1)/K
  have :=Int.emod_add_mul_ediv (x+K-1) K
  have :=Int.emod_nonneg (x+K-1) (show K≠0 by omega)
  have :=Int.emod_lt_of_pos (x+K-1) (show 0<K by omega)
  have u : x≤K*p ∧ K*p<x+K := by unfold p;omega
  have y:=Int.le_of_mul_le_mul_left (show K*b≤K*p by omega) (by omega : 0<K)
  have z:=Int.le_of_mul_le_mul_left (show K*p≤K*M by
    by_cases v : M<p
    · have :=Int.mul_le_mul_of_nonneg_left (show M+1≤p by omega) (by omega : 0≤K);grind
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)) (by omega : 0<K)
  exact ⟨p,y,z,u.1,.inr u.2⟩

def ready (H n P C M b x y m u : Int) : Prop :=
  1≤y ∧ x-y=2*u ∧ y≥H ∧ x+y≤2*H+2*n*P+C ∧
  2*H+2*n*P+C≤x+y+2*(n-m)*(M-b)

theorem enter (g : Spec r t n P b H C j K M)
    (i : 1≤m) (l : m≤n) (s0 : ready H n P C M b x y m u)
    (t0 : P+j≤v) (t1 : v≤P+j+1) (t2 : v≤u) :
    ∃ R Z, Walk r t x y R Z (3*b-3*t+v) ∧ ready H n P C M b R Z (m-1) (u-v) := by
  have :=g.range;have :=g.edge;have :=g.route;have :=g.top
  unfold ready at s0
  obtain ⟨p,h1,h2,h3,h4⟩:=splitCost g (x:=x) (by omega)
  let R:=x+(2*b-p)-(b+v)
  let Z:=y+(b+v)-p
  have hy : 1≤Z ∧ Z≤R ∧ R+Z≤x+y := by unfold Z R;omega
  have hz : Z≤K*(2*b-p) := by
    rcases h4 with f|f
    · subst p;grind
    unfold Z;grind
  have hc : t*(3*r-1)+p-x-y≤(2*r-K)*(b+v) := by
    have :=g.center
    have :=Int.mul_le_mul_of_nonneg_left t0 (by omega : 0≤2*r-K)
    have :=Int.mul_nonneg (show 0≤m-1 by omega) (show 0≤M-b by omega)
    grind
  have h:=Gulf.step (p:=p) (q:=b+v) (w:=2*b-p) (K:=K) (x:=x) (b:=y) (r:=r) (t:=t)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by change 1≤Z ∧ Z≤K*(2*b-p) ∧ Z≤_;omega) (by omega)
  rw [show p+(b+v)+(2*b-p)-3*t=3*b-3*t+v by omega] at h
  refine ⟨R,Z,h,?_⟩
  unfold ready R Z;grind
end E612.Delta
