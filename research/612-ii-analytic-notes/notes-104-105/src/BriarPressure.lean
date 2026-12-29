import BriarBound
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t M : Int} {a u g : Seq} {i k n j m : Nat}

structure Field (r d M : Int) (n : Nat) (a u g : Seq) : Prop extends Scalar r d n a u where
  ct : Checks r a u
  wide : ∀ j, 1≤a j
  pm : 0<M
  pg : per n g
  prod : ∀ j, u j*g j=M*(a j-r*u j)
  adj : ∀ j, g j+g (j+1)≤0

theorem setUp (rk : 2≤r) (pos : 0<n) (aa : per n a) (uu : per n u)
    (wide : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1))
    (ct : Checks r a u) :
    ∃ M g, Field r d M n a u g := by
  have sc:=fromChecks rk pos aa uu hu tr ct
  obtain ⟨M,g,p,e⟩:=denom uu pos hu (fun i=>a i-r*u i)
  refine ⟨M,g,sc,ct,wide,p,?_,e,?_⟩
  · intro j
    have m:=e (j+n)
    rw [aa,uu] at m
    have z : u j*(g (j+n)-g j)=0 := by rw [Int.mul_sub,m,e];omega
    exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp z).resolve_left (by have :=hu j;omega))
  · intro j
    have m:=sc.pair j
    have z:=Int.mul_le_mul_of_nonneg_left m (show 0≤M by omega)
    have l:=congrArg (fun x => x*u (j+1)) (e j)
    have l':=congrArg (fun x => x*u j) (e (j+1))
    by_cases y : 0<g j+g (j+1)
    · have := Int.mul_pos (Int.mul_pos (hu j) (hu (j+1))) y;grind
    omega

theorem direction (f : Field r d M n a u g) (i : Nat) :
    (0<g i → r*u i<a i) ∧ (g i<0 → a i<r*u i) := by
  have v:=f.prod i
  constructor
  · intro b
    have :=Int.mul_pos (f.hu i) b
    by_cases z : a i≤r*u i
    · have :=Int.mul_nonneg (Int.le_of_lt f.pm) (show 0≤r*u i-a i by omega);grind
    omega
  · intro b
    have :=Int.mul_pos (f.hu i) (show 0< -g i by omega)
    by_cases z : r*u i≤a i
    · have :=Int.mul_nonneg (Int.le_of_lt f.pm) (show 0≤a i-r*u i by omega);grind
    omega

theorem fieldFit (f : Field r d M n a u g) (b : 0<k)
    (h : ∀ j, j<k → 0<g (i+2*j+1)) :
    Fit r d (oddAt u i) (evenAt u i) (oddAt a i) (evenAt a i) k := by
  refine ⟨⟨f.hr,fun _ _=>f.hu _,fun _ _=>f.hu _,fun j hj=>(direction f _).1 (h j hj),
    ?_,?_,?_⟩,fun _ _=>f.wide _,?_⟩
  · intro j hj
    apply (direction f _).2
    by_cases z : j<k
    · have :=f.adj (i+2*j);have :=h j z;omega
    have t:=f.adj (i+2*(j-1)+1);have y:=h (j-1) (by omega)
    rw [show i+2*(j-1)+1+1=i+2*j by omega] at t;omega
  · intro j hj
    simp only [oddAt,evenAt,show i+2*(j+1)=i+2*j+2 by omega]
    exact f.triple _
  · intro j hj
    simp only [oddAt,evenAt,show i+2*(j+1)=i+2*j+2 by omega]
    exact f.triple (i+2*j+1)
  · intro j hj
    simp only [oddAt,evenAt,show i+2*(j+1)=i+2*j+2 by omega]
    exact f.ct (i+2*j)
end E612.Briar
