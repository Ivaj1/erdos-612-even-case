import SpruceDual
namespace E612.Spruce
open HalfCore
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r d t M p q h f g s z k D X B A E J : Int} {a u v w : Seq} {i j n : Nat}

abbrev Price := Int → Int → Int
def adjusted (r : Int) (a u : Seq) (k : Int) (P : Price) (i : Nat) :=
  k*bal r a u (i+1)+P (a i) (a (i+1))-P (a (i+1)) (a (i+2))

theorem telescope (P : Price) (i j : Nat) :
    total (adjusted r a u k P) i j =
    k*total (bal r a u) (i+1) j + P (a i) (a (i+1))-P (a (i+j)) (a (i+j+1)) := by
  induction j generalizing i with
  | zero => simp [total]
  | succ j ih =>
    rw [total,total,ih,Int.mul_add,show i+1+j=i+(j+1) by omega]
    unfold adjusted;rw [show i+2=i+1+1 by omega];omega

def spots (u v : Seq) :=
  ∀ i, 0<v (i+1) → u i+u (i+2)<u (i+1) → v i+v (i+1)+v (i+2)≤0

theorem balanced (c : Briar.Field r d M n a u w) (b : Law r a u v n)
    (e : spots u v) : total v 0 n≤0 := by
  have z : ∀ i, hole v i=0 := by
    intro i
    have :=(small v i).2.2.2.2.2.1
    by_cases m : 0<hole v i
    · have a:=tall c.toScalar b m
      have t:=e i a.1 a.2
      rw [simpleHole] at m
      unfold cash at m;omega
    omega
  have y (i j : Nat) : total (hole v) i j=0 := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih => rw [total,z,ih,Int.zero_add]
  have :=upper c b
  rw [y] at this;exact this

structure Target (r k : Int) (a u : Seq) (P : Price) : Prop where
  safe : ∀ i,0<adjusted r a u k P i → r*u (i+1)<a (i+1)
  pair : ∀ i, u (i+2)*adjusted r a u k P i+u (i+1)*adjusted r a u k P (i+1)≤0
  marked : spots (fun i=>u (i+1)) (adjusted r a u k P)

theorem discharge (c : Briar.Field r (t*(3*r-1)) M n a u w)
    {P : Price} (e : Target r k a u P) (z : 0<k) : r*t*n≤total a 0 n := by
  have pa : per n (fun i=>a (i+1)) := by
    intro i;dsimp only;rw [show i+n+1=i+1+n by omega,c.pa]
  have pu : per n (fun i=>u (i+1)) := by
    intro i;dsimp only;rw [show i+n+1=i+1+n by omega,c.pu]
  obtain ⟨N,q,f⟩:=Briar.setUp c.hr c.pos pa pu (fun _=>c.wide _) (fun _=>c.hu _)
    (fun i=>c.triple (i+1)) (fun i=>c.ct (i+1))
  have b : Law r (fun i=>a (i+1)) (fun i=>u (i+1)) (adjusted r a u k P) n := by
    refine ⟨?_,e.safe,e.pair⟩
    intro i; unfold adjusted bal
    rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,c.pa,c.pa,c.pa,c.pu]
  have h:=balanced f b e.marked
  rw [telescope,around (origin c.toScalar).pv,calcTotal c.toScalar rfl,
    show 0+n+1=0+1+n by omega,c.pa 0,c.pa (0+1)] at h
  by_cases m : total a 0 n<r*t*n
  · have :=c.hr
    have :=Int.mul_pos z (Int.mul_pos (show 0<3*r-1 by omega)
      (show 0<r*t*n-total a 0 n by omega))
    omega
  omega

theorem rule (rk : 2≤r) {P : Price} (z : 0<k)
    (law : ∀ (l : Nat) (x y : Seq), 0<l → per l x → per l y →
      (∀ i,1≤x i ∧ x i≤2*(t*(3*r-1))) → (∀ i,1≤y i) →
      (∀ i,x i+x (i+1)+x (i+2)=t*(3*r-1)+y (i+1)) →
      Checks r x y → Target r k x y P) : ¬Large.Counter r t := by
  rintro ⟨l,x,y,g,e,f,h,u,a,b,q⟩
  obtain ⟨_,_,c⟩:=Briar.setUp rk g e f (fun i=>(h i).1) u a b
  have := discharge c (law l x y g e f h u a b) z
  rw [Int.mul_comm r t] at this;omega

end E612.Spruce
