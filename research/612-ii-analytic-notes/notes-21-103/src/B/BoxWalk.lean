import BoxPorts
namespace E612.Seat
open Large Boxes
set_option maxHeartbeats 5400000
set_option linter.unusedVariables false
variable {r t p h j c u v w x y z : Int} {X Y Z A B : Pt} {n k : Nat}

variable {i l o : Nat} {S T : List Nat}

def code (p a : Int) := (a%(p-1)).toNat
def weight (t p j x z u : Int) := (p-1)*(u+1-t)+(2*p+1-3*t)*(j-x-z)

theorem link (s : Setup r t p h j) (a : port r t p h j Z) (b : port r t p h j X)
    (e : code p (j-Z.a)=code p X.a) :
    ∃ n : Nat, Z.a+X.a+(p-1)*(n:Int)=j ∧
      Segment r t Z (seat h) (seat h) X (1-t+(2*p+1-3*t)*(n:Int)) := by
  have hp := s.hp; have i := a.2.2;have k := b.2.2
  have d := Int.emod_nonneg (j-Z.a) (show p-1≠0 by omega)
  have f := Int.emod_nonneg X.a (show p-1≠0 by omega)
  unfold code at e
  have r0 : (j-Z.a)%(p-1)=X.a%(p-1) := by omega
  have l := Int.emod_add_mul_ediv (j-Z.a) (p-1)
  have v := Int.emod_add_mul_ediv X.a (p-1)
  let g := (j-Z.a)/(p-1)-X.a/(p-1)
  have eq : (p-1)*g = j-Z.a-X.a := by unfold g; rw [Int.mul_sub];omega
  have u : 0≤g := by
    by_cases b : g<0
    · have := Int.mul_neg_of_pos_of_neg (show 0<p-1 by omega) b
      omega
    omega
  have d0 : Z.a+X.a+(p-1)*(g.toNat:Int)=j := by rw [Int.toNat_of_nonneg u];omega
  exact ⟨_,d0,bridge s a.1 b.1 a.2.1 b.2.1 d0⟩

def edge (r t p h j : Int) (F : Pt → Pt → Int → Prop) : Graph :=
  fun i l c => ∃ X Z u, port r t p h j X ∧ port r t p h j Z ∧
    Segment r t (seat h) X Z (seat h) u ∧ F X Z u ∧
    code p X.a=i ∧ code p (j-Z.a)=l ∧ weight t p j X.a Z.a u=c

variable {F : Pt → Pt → Int → Prop}

theorem assemble (s : Setup r t p h j) (g : Walk (edge r t p h j F) i l S c) (a : S≠[]) :
    ∃ X Z u, port r t p h j X ∧ port r t p h j Z ∧
    Segment r t (seat h) X Z (seat h) u ∧ code p X.a=i ∧ code p (j-Z.a)=l ∧
      weight t p j X.a Z.a u=c := by
  induction g with
  | stop => contradiction
  | @more x y z v w ys f g ih =>
    obtain ⟨X,B,u,b,d,se,_,h1,h2,h3⟩ := f
    by_cases l0 : ys=[]
    · subst ys;cases g
      exact ⟨X,B,u,b,d,se,h1,h2,by simpa using h3⟩
    obtain ⟨A,Z,l,e,q,k,u1,u2,u3⟩ := ih l0
    obtain ⟨n,i,j0⟩ := link s d e (h2.trans u1.symm)
    refine ⟨X,Z,_,b,q,se.join (j0.join k),h1,u2,?_⟩
    unfold weight at *
    have := congrArg (fun a => (2*p+1-3*t)*a) i
    grind

theorem close (s : Setup r t p h j) (g : Walk (edge r t p h j F) i i S c) (a : c<0) :
    Counter r t := by
  have n : S≠[] := by intro e;subst S;cases g;omega
  obtain ⟨X,Z,u,b,d,q,v,w,e⟩ := assemble s g n
  obtain ⟨k,z,j0⟩ := link s d b (w.trans v.symm)
  apply Failure.counter
  apply (q.join j0).closed
  have hp := s.hp
  apply Int.lt_of_mul_lt_mul_left (a:=p-1) _ (by omega)
  unfold weight at e
  have := congrArg (fun a => (2*p+1-3*t)*a) z
  grind

theorem reduce (s : Setup r t p h j) (g : Walk (edge r t p h j F) i i S c) (a : c<0) :
    (∃ l T d, Walk (edge r t p h j F) l l T d ∧ T.Nodup ∧ T.length≤(p-1).toNat ∧ d<0) ∧
      Counter r t := by
  refine ⟨short g a ?_,close s g a⟩
  rintro i l d ⟨X,_,_,_,_,_,_,e,_,_⟩
  have := s.hp
  have := Int.emod_lt_of_pos X.a (show 0<p-1 by omega)
  unfold code at e;omega
end E612.Seat
