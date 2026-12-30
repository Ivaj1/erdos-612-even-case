import OrielTransfer
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open Harbor
def value (r A B : Int) : Rat := -(price r A B : Rat)/29700000

theorem padding (hr : 320≤r) (A B : Int) :
    price r A B≤1485000*(r-1)*max 0 (depth r A B) := by
  have d : 0≤max 0 (depth r A B) := by omega
  have v:=Int.mul_nonneg (show 0≤r-1 by omega) d
  by_cases k : B≤A
  · have g : edge r A B≤495000*max 0 (depth r A B) := by unfold edge;omega
    have y:=Int.mul_le_mul_of_nonneg_left g (show 0≤3*r-18 by omega)
    have z : (3*r-18)*edge r A B≤1485000*(r-1)*max 0 (depth r A B) := by grind
    unfold price;rw [ite_eq_left k];unfold positive;omega
  rw [flip hr]
  have a:=(nonneg hr (show A≤B by omega)).2
  have : 0≤1485000*(r-1)*max 0 (depth r A B) := by grind
  unfold price;rw [ite_eq_left (show A≤B by omega)];omega

theorem rational (hr : 320≤r) (A B : Int) :
    -Harbor.reserve 9 r A B≤value r A B := by
  have k:=Rat.intCast_le_intCast.mpr (padding hr A B)
  have l : ((max 0 (depth r A B) : Int) : Rat)≤2*max 0 (margin 9 r A B) := by
    unfold margin cut depth
    simp only [show (9:Int)≠7 by decide, ↓reduceIte]
    have p : 0≤max 0 ((B:Rat)/r-2) := by grind
    by_cases a : (0:Int)≤27*r-32-2*(A+B)
    · rw [show max 0 (27*r-32-2*(A+B))=27*r-32-2*(A+B) by omega]
      grind
    rw [show max 0 (27*r-32-2*(A+B))=0 by omega]
    grind
  have e:=Rat.mul_le_mul_of_nonneg_left l
    (show 0≤(r:Rat)-1 by have :=Rat.intCast_le_intCast.mpr hr;grind)
  unfold value Harbor.reserve;grind

theorem safe (hr : 320≤r) : limit 9 r (value r) := by
  intro A B a b lit
  refine ⟨rational hr A B,?_⟩
  have f:=rational hr B A
  unfold value at *
  rw [flip hr A B];grind

def openSide (r : Int) (a : Harbor.Seq) := ∀ i, mark 9 r a i → mark 9 r a (i+3) →
      r-5≤a i ∧ r-5≤a (i+1) ∧ r-5≤a (i+3) ∧ r-5≤a (i+4)

theorem covered {a u : Harbor.Seq} (hr : 320≤r) (s : Harbor.Word 9 r a u) (v : openSide r a) :
    Covered 9 r a u (value r) := by
  refine ⟨safe hr,?_⟩
  intro i h j
  obtain ⟨a1,a2,a3,a4⟩:=v i h j
  have f:=s.triple i;have g:=s.triple (i+1);have k:=s.triple (i+2)
  have b:=Harbor.pair s i;have c:=Harbor.pair s (i+1)
  unfold mark lit at h j
  simp only [Nat.add_assoc,Nat.reduceAdd] at f g k j c
  have st : Step r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) :=
    ⟨hr,a1,a2,a3,a4,s.hu i,s.hu (i+1),s.hu (i+2),by omega,by omega,by omega,b,by grind,by omega,by omega⟩
  have h0:=Rat.intCast_le_intCast.mpr (transfer st)
  unfold value Harbor.cost;grind
end E612.Oriel
