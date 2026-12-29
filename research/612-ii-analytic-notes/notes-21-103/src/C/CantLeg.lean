import ObliqueEnd
namespace E612.Cant
open Large Pairing Oblique Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

abbrev Price := Int → Int → Int
variable {P : Price} {v M : Int}

def pays (r : Int) (P : Price) :=
  ∀ (n i t : Nat) (a u : HalfCore.Seq), 0<t → i+t≤n → Word r a u → per n a → per n u →
    (∀ m, a m≤2*(27*r-9)) → small r a i → small r a (i+t) →
    (∀ m, i<m → m<i+t → ¬small r a m) →
    P (a i) (a (i+1))-P (a (i+t)) (a (i+t+1))≤1000000*Excursion.E r a i t

theorem between (g : pays r P) (s : Word r a u) (pa : per n a) (pu : per n u)
    (w : ∀ m, a m≤2*(27*r-9)) (e : i+k≤n) (l : small r a i) (f : small r a (i+k)) :
    P (a i) (a (i+1))-P (a (i+k)) (a (i+k+1))≤1000000*Excursion.E r a i k := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    by_cases h : k=0
    · subst k;simp [Excursion.E,total]
    by_cases z : ∃ j, i<j ∧ j<i+k ∧ small r a j
    · obtain ⟨j,r0,r1,r2⟩:=z
      let x:=j-i
      let y:=k-x
      have u0 : i+x=j := by unfold x;omega
      have v0 : x+y=k := by unfold y;omega
      have u1 : j+y=i+k := by omega
      have a1:=ih x (by omega) (i:=i) (by omega) l (by rw [u0];exact r2)
      have a2:=ih y (by omega) (i:=j) (by omega) r2 (by rw [u1];exact f)
      rw [u0] at a1;rw [u1] at a2
      have a3:=Excursion.add r a i x y
      unfold G at a3;rw [v0,u0,u1] at a3
      omega
    exact g n i k a u (by omega) e s pa pu w l f (fun m a b c=>z ⟨m,a,b,c⟩)

theorem consume (pay : pays r P) (hr : 120≤r) (g : Segment r 9 A X Z B s) (h : Segment r 9 Z B A X t)
    (l : X.a+A.a≤8*r+2) (f : B.a+Z.a≤8*r+2)
    (e : 3*c=s+(X.a-A.a)+(Z.a-B.a)) :
    P A.a X.a-P Z.a B.a≤1000000*c := by
  obtain ⟨xs,nx,fx,sx⟩:=g.realize
  obtain ⟨ys,ny,fy,_⟩:=h.realize
  have x : 0<xs.length:=List.length_pos_iff.mpr nx
  have y : 0<ys.length:=List.length_pos_iff.mpr ny
  obtain ⟨v,p,a1,pa,pu,v0,v1,ae⟩:=aroundScan (by omega) (by simp [nx]) (fx.cat fy)
  have ex (i) (hi : i<xs.length) : v (i+1)=xs[i] := by
    rw [ae i (by simp;omega),List.getElem_append_left]
  have z : v xs.length=Z := by
    have :=ex (xs.length-1) (by omega)
    rw [Nat.sub_add_cancel x,(fx.ends x).2] at this
    exact this
  have b : v (xs.length+1)=B := by
    rw [ae _ (by simp;omega),List.getElem_append_right (by omega)]
    simpa using (fy.ends y).1 y
  have w:=(fx.matches v v0 ex b).2.2
  have j:=fx.sum

  have s0 : small r (fun i=>(v i).a) 0 := by simp only [small,S,Nat.zero_add,v0,v1];omega
  have s1 : small r (fun i=>(v i).a) (0+xs.length) := by simp only [small,S,Nat.zero_add,z,b];omega
  have t:=between pay p pa pu a1 (i:=0) (k:=xs.length) (by simp) s0 s1
  unfold Excursion.E at t
  simp only [Nat.zero_add,v0,v1,z,b,w] at t
  grind

theorem dual (pay : pays r P) (hr : 120≤r) (a0 : 1≤L) (b0 : 1≤R)
    (l : X.a+L≤8*r+2) (f : Z.a+R≤8*r+2)
    (x0 : Good r 9 X) (z0 : Good r 9 Z) (x1 : X.k<2*r) (z1 : Z.k<2*r)
    (step : Segment r 9 (rim r L X.a) X Z (rim r R Z.a) s)
    (e : 3*c=s+(X.a-L)+(Z.a-R)) :
    P L X.a-P Z.a R≤1000000*c ∧ P R Z.a-P X.a L≤1000000*c := by
  obtain ⟨t,h⟩:=pad hr a0 b0 l f x0 z0 x1 z1
  refine ⟨consume pay hr step h l (by simp only [rim];omega) e, consume pay hr step.rev h.rev f (by simp only [rim];omega) ?_⟩
  simp only [rim];omega

def H (P : Price) (L d : Int) := P L (L+d)-P (L+d) L
end E612.Cant
