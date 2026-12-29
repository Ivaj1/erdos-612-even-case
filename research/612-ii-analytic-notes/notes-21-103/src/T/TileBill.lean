import TileChoice
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}
variable {p q w k j h s v x y z P Q R S N : Int}

def tax (x : Int) := 2*max 0 x + max 0 (-x)
def fee (T V : Tile) := 3*max 0 (V.a-T.b)+tax (V.b-T.c)+tax (T.e-V.c)+3*max 0 (T.f-V.e)
def mass (T : Tile) := T.b+2*T.c+3*T.e
def bill (r t : Int) (T V : Tile) := excess (t*(3*r-1)) T.b T.c T.e - t + fee T V
def expenses (r t : Int) (W : Nat → Tile) (i : Nat) := bill r t (W i) (W (i+1))
def core (r t : Int) (n : Nat) (W : Nat → Tile) :=
  0<n ∧ (∀ i, W (i+n)=W i) ∧ ∀ i, tight r (t*(3*r-1)) (W i)

theorem formula (r t : Int) (T V : Tile) :
    3*move r t T V=bill r t T V+mass V-mass T := by
  have s (x : Int) : 3*max 0 x=tax x+x := by unfold tax;omega
  have y (x : Int) : 3*max 0 x=tax (-x)+2*x := by unfold tax;omega
  have a := s (V.b-T.c)
  have b := y (V.c-T.e)
  rw [show -(V.c-T.e)=T.e-V.c by omega] at b
  have c : max 0 (V.e-T.f)=V.e-T.f+max 0 (T.f-V.e) := by omega
  simp only [move,need,Tile.head,Tile.last,bill,fee,excess,mass]
  rw [Int.mul_sub t,Int.mul_one,←Int.mul_assoc,Int.mul_comm t 3,Int.mul_assoc]
  omega

theorem zeroFee : 0≤fee T V ∧
    (fee T V=0 ↔ V.a≤T.b ∧ V.b=T.c ∧ V.c=T.e ∧ T.f≤V.e) := by
  unfold fee tax;omega

theorem account (r t : Int) (W : Nat → Tile) (i n : Nat) :
    3*total (fare r t W) i n =
      total (expenses r t W) i n+mass (W (i+n))-mass (W i) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    have v := ih (i+1)
    have h : 3*fare r t W i=expenses r t W i+mass (W (i+1))-mass (W i) := formula _ _ _ _
    rw [total,total,show i+(n+1)=i+1+n by omega]
    omega

theorem close (a : core r t n W) (b : total (expenses r t W) 0 n<0) : Large.Counter r t := by
  have z := account r t W 0 n
  rw [a.2.1 0] at z
  exact negative ⟨a.1,a.2.1,fun i=>trueLocal (a.2.2 i)⟩ (by omega)

theorem reduce (a : Loop r t n W) (b : total (fare r t W) 0 n<0) :
    ∃ V, core r t n V ∧ total (expenses r t V) 0 n<0 := by
  let K := fun (T V : Tile) =>
    V.a≤T.a ∧ V.b=T.b ∧ V.c=T.c ∧ V.e=T.e ∧ V.f≤T.f ∧ tight r (t*(3*r-1)) V
  have f (T : Tile) : ∃ V, Local r (t*(3*r-1)) T → K T V := by
    by_cases l : Local r (t*(3*r-1)) T
    · obtain ⟨x,y,m,i,s⟩ := shrink l
      exact ⟨⟨x,T.b,T.c,T.e,y⟩,fun _=>⟨m,rfl,rfl,rfl,i,s⟩⟩
    exact ⟨T,fun h=>False.elim (l h)⟩
  let V := fun i=>Classical.choose (f (W i))
  have v (i : Nat) : K (W i) (V i) := Classical.choose_spec (f (W i)) (a.2.2 i)
  have c : core r t n V := by
    refine ⟨a.1,?_,fun i=>(v i).2.2.2.2.2⟩
    intro i;unfold V;rw [a.2.1]
  have z (i : Nat) : expenses r t V i≤expenses r t W i := by
    obtain ⟨_,u,j,k,g,_⟩ := v i
    obtain ⟨p,m,l,x,_,_⟩ := v (i+1)
    unfold expenses bill excess fee
    rw [u,j,k,m,l,x]
    omega
  have s (i m : Nat) : total (expenses r t V) i m≤total (expenses r t W) i m := by
    induction m generalizing i with
    | zero => simp [total]
    | succ m ih =>
      rw [total,total];have := ih (i+1);have := z i;omega
  have e := account r t W 0 n
  rw [a.2.1 0] at e
  exact ⟨V,c,by have := s 0 n;omega⟩

theorem compressed :
    Large.Counter r t ↔ ∃ n W, core r t n W ∧ total (expenses r t W) 0 n<0 := by
  constructor
  · intro h
    obtain ⟨n,W,a,b⟩ := loopIff.mp h
    exact ⟨n,reduce a b⟩
  rintro ⟨n,W,a,b⟩; exact close a b
end E612.Fold
