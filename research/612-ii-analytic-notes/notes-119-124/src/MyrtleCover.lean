import MyrtleTransfer
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open Harbor
def value (r A B : Int) : Rat := -(price r A B : Rat)/277200000

theorem padding (hr : 200≤r) (A B : Int) :
    price r A B≤13860000*(r-1)*max 0 (depth r A B) := by
  have d : 0≤max 0 (depth r A B) := by omega
  have v:=Int.mul_nonneg (show 0≤r-1 by omega) d
  by_cases k : B≤A
  · have g : edge r A B≤4620000*max 0 (depth r A B) := by unfold edge;omega
    have y:=Int.mul_le_mul_of_nonneg_left g (show 0≤3*r-12 by omega)
    have z : (3*r-12)*edge r A B≤13860000*(r-1)*max 0 (depth r A B) := by grind
    unfold price;rw [ite_eq_left k];unfold positive;omega
  rw [flip hr]
  have a:=(nonneg hr (show A≤B by omega)).2
  have : 0≤13860000*(r-1)*max 0 (depth r A B) := by grind
  unfold price;rw [ite_eq_left (show A≤B by omega)];omega

theorem rational (hr : 200≤r) (A B : Int) :
    -Harbor.reserve 8 r A B≤value r A B := by
  have k:=Rat.intCast_le_intCast.mpr (padding hr A B)
  have l : ((max 0 (depth r A B) : Int) : Rat)≤2*max 0 (margin 8 r A B) := by
    unfold margin cut depth
    simp only [show (8:Int)≠7 by decide, ↓reduceIte]
    have p : 0≤max 0 ((B:Rat)/r-2) := by grind
    by_cases a : (0:Int)≤24*r-28-2*(A+B)
    · rw [show max 0 (24*r-28-2*(A+B))=24*r-28-2*(A+B) by omega]
      grind
    rw [show max 0 (24*r-28-2*(A+B))=0 by omega]
    grind
  have e:=Rat.mul_le_mul_of_nonneg_left l
    (show 0≤(r:Rat)-1 by have :=Rat.intCast_le_intCast.mpr hr;grind)
  unfold value Harbor.reserve;grind

theorem safe (hr : 200≤r) : limit 8 r (value r) := by
  intro A B a b lit
  refine ⟨rational hr A B,?_⟩
  have f:=rational hr B A
  unfold value at *
  rw [flip hr A B];grind

def arm (r L x p q w : Int) : Prop :=
  w=1 ∧ 13≤q ∧ q≤18 ∧ 5≤p ∧ p+q≤23 ∧ L≤r-6 ∧ 4*r+L+2<x

theorem detect (s : Gate r L x y z R p q w) (b : p+q+w≤24)
    (v : w=1) (h : 4*r+L+2<x) : arm r L x p q w := by
  obtain ⟨hq,hw,hp,up,_,_⟩:=rawSize s b
  have :=rawNarrow s b v
  have p0 : 5≤p := by
    by_cases d : p≤4
    · have :=Int.mul_le_mul_of_nonneg_right d (show 0≤r by have :=s.hr;omega)
      have :=s.hl;omega
    omega
  unfold arm;omega

theorem clear (s : Gate r L x y z R p q w)
    (h : ¬arm r L x p q w) (j : ¬arm r R z w q p) : Step r L x y z R p q w := by
  refine ⟨s,?_,?_⟩
  · intro b e;by_cases y : 4*r+L+2<x
    · exact False.elim (h (detect s b e y))
    omega
  intro b e;by_cases y : 4*r+R+2<z
  · exact False.elim (j (detect s.rev (by omega) e y))
  omega

def special (r : Int) (a u : Harbor.Seq) (i : Nat) :=
  arm r (a i) (a (i+1)) (u (i+1)) (u (i+2)) (u (i+3)) ∨
  arm r (a (i+4)) (a (i+3)) (u (i+3)) (u (i+2)) (u (i+1))

def openSide (r : Int) (a u : Harbor.Seq) := ∀ i, mark 8 r a i → mark 8 r a (i+3) →
    ¬special r a u i

theorem raw {a u : Harbor.Seq} (hr : 200≤r) (s : Harbor.Word 8 r a u) (i : Nat)
    (h : mark 8 r a i) (j : mark 8 r a (i+3)) :
    Gate r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) := by
  have f:=s.triple i;have g:=s.triple (i+1);have k:=s.triple (i+2)
  have b:=Harbor.pair s i;have c:=Harbor.pair s (i+1)
  unfold mark lit at h j
  simp only [Nat.add_assoc,Nat.reduceAdd] at f g k j c
  exact ⟨hr,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),by omega,by omega,
    by omega,b,by grind,by omega,by omega⟩

theorem covered {a u : Harbor.Seq} (hr : 200≤r) (s : Harbor.Word 8 r a u)
    (v : openSide r a u) : Covered 8 r a u (value r) := by
  refine ⟨safe hr,?_⟩
  intro i h j
  have g:=v i h j
  have st:=clear (raw hr s i h j) (fun d=>g (.inl d)) (fun d=>g (.inr d))
  have h0:=Rat.intCast_le_intCast.mpr (transfer st)
  unfold value Harbor.cost;grind
end E612.Myrtle
