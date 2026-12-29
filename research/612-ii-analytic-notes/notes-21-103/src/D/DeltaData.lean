import DeltaArm
namespace E612.Delta
open Large Gulf
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J Y M R Q : Int}


structure Plan (r n K : Int) : Prop where
  range : 16≤r ∧ 2≤n ∧ 8*n≤r ∧ 2*r≤23*n ∧ 1≤K ∧ K≤r
  count : (6≤n ∧ 10*n≤r ∧ r≤10*n+9 ∧ K=5*n) ∨
    (2≤n ∧ n≤6 ∧ 10*n-6≤r ∧ r≤10*n+3 ∧ r<60 ∧
     ((n=2 ∧ r≤18 ∧ K=10) ∨ (n=2 ∧ 19≤r ∧ K=11) ∨
      (n=3 ∧ r≤25 ∧ K=14) ∨ (n=3 ∧ 26≤r ∧ K=15) ∨ (4≤n ∧ K=5*n)))

theorem plan (y : 16≤r) : ∃ n K, Plan r n K := by
  by_cases a : 60≤r
  · exact ⟨r/10,5*(r/10),by constructor <;> omega⟩
  let n:=(r+6)/10
  let K:=if 19≤r ∧ r≤23 then 11 else if 24≤r ∧ r≤25 then 14 else 5*n
  refine ⟨n,K,?_⟩
  unfold K n
  (repeat' split) <;> constructor <;> omega

structure Data (r t n P b H C j K M e F : Int) : Prop where
  count : Plan r n K
  rem : 58≤t ∧ (2*r-1)*P=t*(3*r-1)+e ∧ 0≤e ∧ e≤2*r-2
  link : 1≤H ∧ H≤4 ∧ 2*C=2*r-4*n-e-3*H ∧ C%2=0
  cut : 4*n*F≤2*r+e-H ∧ 2*r+e-H<4*n*(F+1) ∧ b=P-t-F
  rate : 2*n*j≤C ∧ C<2*n*(j+1)
  sides : b≤M ∧ H+2*n*P+C≤K*M ∧ (M=b ∨ K*M<H+2*n*P+C+K)

theorem run (hn : Plan r n K) (ht : 58≤t) : ∃ P b H C j M e F, Data r t n P b H C j K M e F := by
  have :=hn.range
  let d:=t*(3*r-1)
  let P:=(d+2*r-2)/(2*r-1)
  let e:=(2*r-1)*P-d
  let H:=1+((3*(2*r-4*n-e-3))%4)
  let C:=(2*r-4*n-e-3*H)/2
  let F:=(2*r+e-H)/(4*n)
  let b:=P-t-F
  let j:=C/(2*n)
  let M:=max b ((H+2*n*P+C+K-1)/K)
  refine ⟨P,b,H,C,j,M,e,F,hn,?_,?_,?_,?_,?_⟩
  · have :=Int.emod_add_mul_ediv (d+2*r-2) (2*r-1)
    have :=Int.emod_nonneg (d+2*r-2) (show 2*r-1≠0 by omega)
    have :=Int.emod_lt_of_pos (d+2*r-2) (show 0<2*r-1 by omega)
    refine ⟨ht,by unfold e d;omega,?_⟩
    unfold e P;omega
  · unfold C H;omega
  · have :=Int.emod_add_mul_ediv (2*r+e-H) (4*n)
    have :=Int.emod_nonneg (2*r+e-H) (show 4*n≠0 by omega)
    have :=Int.emod_lt_of_pos (2*r+e-H) (show 0<4*n by omega)
    unfold b F;rw [Int.mul_add,Int.mul_one];omega
  · have :=Int.emod_add_mul_ediv C (2*n)
    have :=Int.emod_nonneg C (show 2*n≠0 by omega)
    have :=Int.emod_lt_of_pos C (show 0<2*n by omega)
    unfold j;rw [Int.mul_add,Int.mul_one];omega
  have :=Int.emod_add_mul_ediv (H+2*n*P+C+K-1) K
  have :=Int.emod_nonneg (H+2*n*P+C+K-1) (show K≠0 by omega)
  have :=Int.emod_lt_of_pos (H+2*n*P+C+K-1) (show 0<K by omega)
  have :=Int.mul_le_mul_of_nonneg_left (show (H+2*n*P+C+K-1)/K≤M by unfold M;omega) (by omega : 0≤K)
  by_cases x : M=b
  · exact ⟨by omega,by omega,.inl x⟩
  rw [show M=(H+2*n*P+C+K-1)/K by unfold M at *;omega]
  exact ⟨by unfold M at *;omega,by omega,.inr (by omega)⟩
end E612.Delta
