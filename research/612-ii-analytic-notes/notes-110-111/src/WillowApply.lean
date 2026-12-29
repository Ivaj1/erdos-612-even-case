import WillowPrice
namespace E612.Willow
open HalfCore Spruce
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t k A B C D X Y Z M : Int} {a u w v x y R L T : Seq} {i j n : Nat}

variable {P : Price} {H : Int}

def close (u v : Seq) :=
  (∀ i,u (i+1)*v i+u i*v (i+1)≤0) ∧ spots u v

theorem enough (b : Regular r t d P) (c : Briar.Field r d M n a u w)
    (hi : ∀ i,a i≤2*d) (hd : d=t*(3*r-1))
    (z : 3*t≤2*H) (p : H≤r+t+1) (h : 0≤H)
    (e : close (turn u (3*j+1)) (rounds (cost r t a P) j)) :
    r*t*n≤total a 0 n := by
  obtain ⟨pv,s,_⟩:=record b c hi hd z p h
  obtain ⟨py,sum,high⟩:=basic pv j
  let l := 3*j+1
  have tr : ∀ i,turn a l i+turn a l (i+1)+turn a l (i+2)=d+turn u l (i+1) := by
    intro i;unfold turn
    rw [show i+1+l=i+l+1 by omega,show i+2+l=i+l+2 by omega]
    exact c.triple _
  have ct : Checks r (turn a l) (turn u l) := by
    intro i;unfold turn
    rw [show i+1+l=i+l+1 by omega,show i+2+l=i+l+2 by omega]
    exact c.ct _
  obtain ⟨_,_,f⟩:=Briar.setUp c.hr c.pos (shiftPer c.pa l) (shiftPer c.pu l)
    (fun i=>c.wide (i+l)) (fun i=>c.hu (i+l)) tr ct
  have m : Law r (turn a l) (turn u l) (rounds (cost r t a P) j) n := by
    refine ⟨py,?_,e.1⟩
    intro i y;unfold turn l;rw [←Nat.add_assoc];exact s _ (high i y)
  have y :=balanced f m e.2
  rw [sum,balance c.pa] at y;omega

theorem criterion (hr : 2≤r) (b : Regular r t (t*(3*r-1)) P)
    (z : 3*t≤2*H) (p : H≤r+t+1) (h : 0≤H)
    (pass : ∀ (l : Nat) (x y : Seq), 0<l → per l x → per l y →
      (∀ i,1≤x i ∧ x i≤2*(t*(3*r-1))) → (∀ i,1≤y i) →
      (∀ i,x i+x (i+1)+x (i+2)=t*(3*r-1)+y (i+1)) → Checks r x y →
      ∃ j,close (turn y (3*j+1)) (rounds (cost r t x P) j)) :
    ¬Large.Counter r t := by
  rintro ⟨l,x,y,g,e,f,s,u,a,c,q⟩
  obtain ⟨_,_,v⟩:=Briar.setUp hr g e f (fun i=>(s i).1) u a c
  obtain ⟨j,m⟩:=pass l x y g e f s u a c
  have :=enough b v (fun i=>(s i).2) rfl z p h m
  rw [Int.mul_comm r t] at this;omega


end E612.Willow
