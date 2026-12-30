import MyrtleTotal
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem side (s : Gate r L x y z R p q w) :
    (q-p)*x≤p*((2*q-24)*r+8-p+L) := by
  have a:=s.lo;have b:=s.t;have c:=s.e
  rw [show (2*q-24)*r+8-p+L=2*r*q-y-x by grind];grind

theorem lastTwo (s : Gate r L x y z R p q w) (u : arm r L x p q w) :
    p+q=22 ∨ p+q=23 := by
  unfold arm at u
  by_cases b : 22≤p+q
  · omega
  have a:=side s
  have hr:=s.hr;have hl:=s.hl
  have j : q=13 ∨ q=14 ∨ q=15 ∨ q=16 := by omega
  have g : p=5 ∨ p=6 ∨ p=7 ∨ p=8 := by omega
  rcases j with rfl|rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl|rfl <;> omega

theorem minorSpan (s : Gate r L x y z R p q w) (m0 : p+q+w≤23) :
    4*x≤18*r+9*L ∨ 3*x≤16*r+4*L := by
  obtain ⟨hq,hw,hp,hx0,_,_⟩:=rawSize s (by omega)
  have hr:=s.hr;have hl:=s.hl;have hx:=s.hx
  have u:=side s
  by_cases b : p≤5
  · have :=Int.mul_le_mul_of_nonneg_right b (show 0≤r by omega)
    omega
  have j : q=13 ∨ q=14 ∨ q=15 ∨ q=16 := by omega
  have g : p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
  rcases j with rfl|rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl|rfl <;> omega

theorem debit (s : Gate r L x y z R p q w) (a : arm r L x p q w) :
    price r R z-price r x L≤277200000*(Harbor.cost 8 r p q w+r) := by
  have sum:=lastTwo s a
  unfold arm at a
  obtain ⟨_,_,_,_,zz,b⟩:=rawSize s (by omega)
  have l:=s.lo;have t:=s.hi;have hr:=s.hr;have hl:=s.hl
  rw [a.1,Int.one_mul] at zz
  have i:=incline hr (show R≤x by omega)
  have j:=incline hr (show L≤z by omega)
  have h : price r R z=positive r R z := by unfold price;rw [ite_eq_left (show z≤R by omega)]
  have k : price r x L=positive r x L := by unfold price;rw [ite_eq_left (show L≤x by omega)]
  rw [h,k];unfold positive Harbor.cost
  rcases sum with u|u
  · have g : roof r R z≤roof r x L := by unfold roof tilt;omega
    have v : inside r R z≤inside r x L := by unfold inside;omega
    have w1:=Int.mul_le_mul_of_nonneg_left v (show 0≤3*r-1 by omega)
    have w2:=Int.mul_le_mul_of_nonneg_left (show inside r x L≤roof r x L by unfold inside;omega)
      (show 0≤3*r-1 by omega)
    have w3:=cushion hr hl (by omega) b (minorSpan s (by omega))
    rw [show p+q+w-3*8= -1 by omega,Int.mul_neg,Int.mul_one];omega
  have g : roof r R z≤roof r x L+17325000 := by unfold roof tilt;omega
  have v : inside r R z≤inside r x L+17325000 := by unfold inside;omega
  have k1:=Int.mul_le_mul_of_nonneg_left v (show 0≤3*r-1 by omega)
  have k2 : edge r R z≤edge r x L+75600000 := by unfold edge depth;omega
  have k3:=Int.mul_le_mul_of_nonneg_left k2 (show 0≤3*r-12 by omega)
  rw [show p+q+w-3*8=0 by omega,Int.mul_zero]
  rw [Int.mul_add] at k1 k3
  omega

theorem either (s : Gate r L x y z R p q w) :
    price r R z-price r x L≤277200000*Harbor.cost 8 r p q w ∨
      ((arm r L x p q w ∨ arm r R z w q p) ∧
      price r R z-price r x L≤277200000*(Harbor.cost 8 r p q w+r)) := by
  by_cases a : arm r L x p q w
  · exact .inr ⟨.inl a,debit s a⟩
  by_cases b : arm r R z w q p
  · have e:=debit s.rev b
    rw [flip s.hr L x,flip s.hr z R] at e
    unfold Harbor.cost at *
    rw [show w+q+p=p+q+w by omega] at e
    exact .inr ⟨.inr b,by omega⟩
  exact .inl (transfer (clear s a b))
end E612.Myrtle
