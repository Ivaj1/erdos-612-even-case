import TideLimit
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



def pays (r : Int) (P : Int → Int → Rat) := ∀ L x y z R p w,
  Window r L x y z R p 15 w → L≤x → z≤R → p+w≤11 →
  ((12-p-w:Int):Rat)≤P x L-P R z

def strip (r x z n p w : Int) : Prop := ∀ i : Int, 0≤i → i<n →
  let U:=x-i*(15-w)
  let V:=z-i*(15-p)
  V-(15-p)≤U ∧ V≤U-(15-w) ∧
  Window r (V-(15-p)) U (27*r+6-U-V) V (U-(15-w)) p 15 w

theorem stripSum {f : Int → Rat} (h : pays r (fun x L => f x-f L)) (g : p+w≤11)
    (s : strip r x z n p w) (a : 0≤n) :
    (((12-p-w)*n:Int):Rat)≤f x-f (x-n*(15-w)) + (f z-f (z-n*(15-p))) := by
  suffices t : ∀ j : Nat, j≤n →
      (((12-p-w)*(j:Int):Int):Rat)≤f x-f (x-(j:Int)*(15-w))+(f z-f (z-(j:Int)*(15-p))) by
    have := t n.toNat (by omega)
    rw [Int.toNat_of_nonneg a] at this
    exact this
  intro j
  induction j with
  | zero =>
    rw [show ((0:Nat):Int)=0 from rfl, Int.zero_mul,Int.zero_mul];grind
  | succ j ih =>
    intro d
    have u:=s j (by omega) (by omega)
    have b:=h _ _ _ _ _ _ _ u.2.2 u.1 u.2.1 g
    have e:=ih (by omega)
    rw [show x-(j.succ:Int)*(15-w)=x-(j:Int)*(15-w)-(15-w) by grind,
        show z-(j.succ:Int)*(15-p)=z-(j:Int)*(15-p)-(15-p) by grind,
        show (12-p-w)*(j.succ:Int)=(12-p-w)*(j:Int)+(12-p-w) by grind]
    grind

theorem fill (g : 16≤r) (i : 1≤x) (j : 1≤z) (l : 1≤z-(15-p)) (u : z≤x-(15-w))
    (d : sector r x (z-(15-p))) (a : sector r (x-(15-w)) z)
    (b : Shore.fit r 15 x z p) (e : Shore.fit r 15 z x w) :
    Window r (z-(15-p)) x (27*r+6-x-z) z (x-(15-w)) p 15 w := by
  apply useFit g;exact ⟨by omega,i,j,l,by omega,d,a,by omega,by omega,by omega,b,e⟩

theorem ray1 (ha : 1≤a) : strip (860*a+2) (2100*a) (610*a) (20*a-1) 6 2 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega

theorem ray2 (ha : 1≤a) : strip (860*a+2) (2945*a) (850*a) (30*a) 7 2 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega

theorem ray3 (ha : 1≤a) : strip (860*a+2) (1840*a) (1100*a) (25*a) 5 3 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega

theorem ray4 (ha : 1≤a) : strip (860*a+2) (3605*a) (1540*a) (55*a) 7 3 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega

theorem ray5 (ha : 1≤a) : strip (860*a+2) (4405*a) (2540*a) (55*a) 7 4 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega
end E612.Tide
