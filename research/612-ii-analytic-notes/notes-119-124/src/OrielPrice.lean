import OrielRates
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

def tilt (r B : Int) := min (4*B) (min (3*B+2*r) (2*B+5*r))
def roof (r A B : Int) := max 0 (110000*(94*r-5*A-5*tilt r B))
def depth (r A B : Int) := 27*r-32-2*(A+B)
def edge (r A B : Int) :=
  max 0 (min (max (412500*(depth r A B)) (18000*(25*(depth r A B)-3*r)))
    (412500*((depth r A B)+max 0 (5*r-4*B))))
def inside (r A B : Int) := min (F r A-F r B) (roof r A B)
def positive (r A B : Int) :=
  min (9900000*(A-B)+(3*r-1)*inside r A B) ((3*r-18)*edge r A B)
def price (r A B : Int) := if B≤A then positive r A B else -positive r B A

theorem nonneg (hr : 320≤r) (h : B≤A) : 0≤inside r A B ∧ 0≤positive r A B := by
  have e:=incline hr h
  have l : 0≤inside r A B := by unfold inside roof;omega
  have :=Int.mul_nonneg (show 0≤3*r-1 by omega) l
  have :=Int.mul_nonneg (show 0≤3*r-18 by omega) (show 0≤edge r A B by unfold edge;omega)
  unfold positive;omega

theorem flip (hr : 320≤r) (A B : Int) : price r A B= -price r B A := by
  by_cases k : A=B
  · subst B
    have h:=(nonneg hr (Int.le_refl A)).2
    have b : inside r A A=0 := by unfold inside roof;omega
    unfold price; unfold positive at *
    rw [b,Int.mul_zero] at *
    simp only [ite_eq_left (Int.le_refl A)]
    omega
  unfold price;split <;> split <;> omega

theorem stay (hr : 320≤r) (b : r-5≤B) (h : B≤A) (x : 4*A≤27*r) (e : 3*(A+B)≤25*r) :
    F r A-F r B≤roof r A B := by
  have u : F r A≤7145424*r := by have := ceiling r A;omega
  have w : 5*A+5*tilt r B≤94*r := by unfold tilt;omega
  have d1 : tilt r B≤4*B := by unfold tilt;omega
  have d2 : tilt r B≤3*B+2*r := by unfold tilt;omega
  have d3 : tilt r B≤2*B+5*r := by unfold tilt;omega
  have v : 7145424*r-F r B≤110000*(94*r-5*A-5*tilt r B) := by
    rcases active hr B with a|a|a|a|a|a|a|a|a|a|a|a <;> omega
  unfold roof;omega

theorem cushion (hr : 320≤r) (b : r-5≤B) (h : B≤A) (e : A+B≤13*r)
    (t : 3*A≤11*(r+B) ∨ A≤6*r+2*B) :
    9900000*(A-B)+(3*r-1)*roof r A B≤(3*r-18)*edge r A B := by
  have a : 0≤edge r A B := by unfold edge;omega
  have u : 0≤roof r A B := by unfold roof;omega
  have l : 9900000*(A-B)+959*roof r A B≤942*edge r A B := by
    unfold roof tilt edge depth
    rcases t with t|t <;> omega
  have v : roof r A B≤edge r A B := by omega
  have := Int.mul_le_mul_of_nonneg_left v (show 0≤3*r-960 by omega)
  grind

theorem exposed (s : Step r L x y z R p q w) (m0 : p+q+w≤27) (h : L≤x) :
    price r x L=9900000*(x-L)+(3*r-1)*inside r x L := by
  obtain ⟨_,_,_,_,_,e⟩:=size s m0
  have v:=cushion s.hr s.hl h e (span s m0)
  have u : inside r x L≤roof r x L := by unfold inside;omega
  have :=Int.mul_le_mul_of_nonneg_left u (show 0≤3*r-1 by have :=s.hr;omega)
  unfold price positive
  rw [ite_eq_left h];omega

theorem exposedLoss (s : Step r L x y z R p q w) (m0 : p+q+w≤26) (h : L≤x) :
    price r x L=9900000*(x-L)+(3*r-1)*(F r x-F r L) := by
  rw [exposed s (by omega) h]
  obtain ⟨_,v,u⟩:=load s m0
  have :=stay s.hr s.hl h v u
  rw [show inside r x L=F r x-F r L by unfold inside;omega]
end E612.Oriel
