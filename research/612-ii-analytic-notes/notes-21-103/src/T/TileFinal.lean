import TileTight
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}
variable {p q w k j h s v x y z P Q R S N : Int}

def tight (r d : Int) (T : Tile) :=
  tip r d T.b T.c T.e (excess d T.b T.c T.e)
    (excess d T.a T.b T.c) (excess d T.c T.e T.f)

theorem restore (T : Tile) (d : Int) :
    edge T.b T.c T.e (excess d T.a T.b T.c)
      (excess d T.b T.c T.e) (excess d T.c T.e T.f)=T := by
  simp only [edge,excess]
  rw [show T.e+(T.a+T.b+T.c-d)-(T.b+T.c+T.e-d)=T.a by omega,
      show T.b+(T.c+T.e+T.f-d)-(T.b+T.c+T.e-d)=T.f by omega]

theorem trueLocal (h : tight r d T) : Local r d T := by
  have a := h.1;unfold active at a; rwa [restore] at a

theorem shrink (h : Local r d T) :
    ∃ a f, a≤T.a ∧ f≤T.f ∧ tight r d ⟨a,T.b,T.c,T.e,f⟩ := by
  rw [← restore T d] at h
  obtain ⟨i,k,y,s,v⟩ := leastTip h
  let q := excess d T.b T.c T.e
  refine ⟨T.e+i-q,T.b+k-q,by unfold q excess at *;omega,by unfold q excess at *;omega,?_⟩
  change tip r d T.b T.c T.e q (excess d (T.e+i-q) T.b T.c) (excess d T.c T.e (T.b+k-q))
  rw [show excess d (T.e+i-q) T.b T.c=i by unfold q excess;omega,
    show excess d T.c T.e (T.b+k-q)=k by unfold q excess;omega]
  exact y

def Menu (r t : Int) (F : Face → Int) :=
  ∀ T, tight r (t*(3*r-1)) T → 2*t*r≤T.a+F T.head+T.f+F T.last.rev

theorem complete {F : Face → Int} (v : Lip F) :
    Menu r t F ↔ Charge r t F := by
  constructor
  · intro m T h
    obtain ⟨a,f,x,y,z⟩ := shrink h
    have a0 := oneUnit v a T.b T.c T.e _ x
    have f0 := oneUnit v f T.e T.c T.b _ y
    have l := m _ z
    simp only [Tile.head,Tile.last,Face.rev] at l ⊢
    omega
  intro l T k
  exact l _ (trueLocal k)

theorem classificationTest (hr : 2≤r) (ht : 1≤t) :
    ¬ Large.Counter r t ↔ ∃ F : Face → Int, Odd F ∧ Lip F ∧ Menu r t F := by
  rw [reflected hr ht]
  constructor
  · rintro ⟨F,o,l,p⟩; exact ⟨F,o,l,(complete l).mpr p⟩
  rintro ⟨F,o,l,p⟩; exact ⟨F,o,l,(complete l).mp p⟩

def compress (r d : Int) (T : Tile) :=
  code r d T.b T.e (excess d T.b T.c T.e) (excess d T.a T.b T.c) (excess d T.c T.e T.f)

theorem triple (h : tight r d T) : valid d T.b T.c T.e (excess d T.b T.c T.e) := by
  have z := trueLocal h; exact ⟨z.b0,z.c0,z.e0,z.q,by unfold excess;omega⟩

theorem inject (hr : 2≤r) (u : tight r d T) (v : tight r d V)
    (i : T.b=V.b) (j : T.c=V.c) (k : T.e=V.e) (m : compress r d T=compress r d V) : T=V := by
  have y := triple u
  unfold tight at u v
  unfold compress at m
  rw [←i,←j,←k] at v m
  obtain ⟨a,f⟩ := unique hr y u v m
  rw [←restore T d,←restore V d]
  rw [←i,←j,←k,a,f]

theorem nine (h : 16≤r) (u : tight r (9*(3*r-1)) T) :
    0≤compress r (9*(3*r-1)) T ∧ compress r (9*(3*r-1)) T<25 := by
  have y := triple u
  have x := index (by omega : 2≤r) y u
  have z := nineSize h y.2.2.2.1
  unfold compress;omega

theorem twelve (u : tight 12 (10*(3*12-1)) T) :
    0≤compress 12 (10*(3*12-1)) T ∧ compress 12 (10*(3*12-1)) T<29 := by
  have y := triple u
  have x := index (by decide : (2:Int)≤12) y u
  have z := twelveSize y.2.2.2.1
  unfold compress;omega
end E612.Fold
