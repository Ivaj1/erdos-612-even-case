import MyrtleDebit
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

def gap (r A B : Int) := 12*r-14-A-B
def guard (r A B : Int) :=
  max 0 (min (25200000*(gap r A B)) (max (2800000*(9*(gap r A B)-2*r))
    (23100000*(gap r A B)+962500*max 0 (12*B+2*(gap r A B)-11*r))))
def wall (r A B : Int) := (r-4)*guard r A B
def room (r : Int) := 700000*r*(r-4)
def extra (r A B : Int) := min (room r) (wall r A B-price r A B)

theorem top (hr : 200≤r) (A B : Int) :
    price r A B≤(3*r-12)*edge r A B := by
  by_cases v : B≤A
  · unfold price;rw [ite_eq_left v];unfold positive;omega
  rw [flip hr]; have :=(nonneg hr (show A≤B by omega)).2
  have :=Int.mul_nonneg (show 0≤3*r-12 by omega) (show 0≤edge r A B by unfold edge;omega)
  unfold price;rw [ite_eq_left (show A≤B by omega)];omega

theorem band (hr : 200≤r) (A B : Int) :
    0≤extra r A B ∧ extra r A B≤room r ∧ price r A B+extra r A B≤wall r A B := by
  have p : 3*edge r A B≤guard r A B := by unfold edge depth guard gap;omega
  have v:=Int.mul_le_mul_of_nonneg_left p (show 0≤r-4 by omega)
  have b:=top hr A B
  have d : price r A B≤wall r A B := by unfold wall;grind
  have l : 0≤room r := by
    unfold room;exact Int.mul_nonneg (by omega) (by omega)
  unfold extra;omega

theorem upper (hr : 200≤r) (A B : Int) :
    wall r A B≤13860000*(r-1)*max 0 (depth r A B) := by
  have h : guard r A B≤13860000*max 0 (depth r A B) := by
    unfold guard gap depth;omega
  have v:=Int.mul_le_mul_of_nonneg_left h (show 0≤r-4 by omega)
  have b : 0≤max 0 (depth r A B) := by omega
  unfold wall;grind

theorem ready (s : Gate r L x y z R p q w) (b : p+q+w≤24) :
    gap r x L≥3*r ∨ 6*L+gap r x L≥6*r := by
  obtain ⟨hq,hw,hp,hx0,_,_⟩:=rawSize s b
  have hr:=s.hr;have hl:=s.hl
  have u:=side s
  unfold gap
  by_cases d : p≤7
  · have :=Int.mul_le_mul_of_nonneg_right d (show 0≤r by omega)
    omega
  have j : q=13 ∨ q=14 ∨ q=15 := by omega
  have g : p=8 ∨ p=9 ∨ p=10 := by omega
  rcases j with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> omega

theorem charged (s : Gate r L x y z R p q w) (b : p+q+w≤24) :
    extra r x L=room r := by
  have hr:=s.hr
  have q:=(rawSize s b).2.2.2.2.2
  have j:=ready s b
  have p : 3*edge r x L+700000*r≤guard r x L := by
    unfold guard edge depth;unfold gap at *;omega
  have k:=Int.mul_le_mul_of_nonneg_left p (show 0≤r-4 by omega)
  have :=top hr x L
  have d : room r≤wall r x L-price r x L := by unfold wall room;grind
  unfold extra;omega
end E612.Myrtle
