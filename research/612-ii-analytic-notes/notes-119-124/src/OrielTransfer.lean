import OrielRight
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem farCap (s : Step r L x y z R p q w) (d : m=p+q+w-27) (h : 1≤m) (v : 16≤q) :
    edge r R z≤edge r x L+9000000*m := by
  have b:=s.hw;have a:=s.lo;have t:=s.hi
  have e : p-w≤10*m ∧ p-w+2*max 0 (p-q)≤10*m := by omega
  have f : capOne r (depth r R z)≤capOne r (depth r x L)+9000000*m := by
    unfold capOne depth;omega
  have j : capTwo r (depth r R z) z≤capTwo r (depth r x L) L+9000000*m := by
    unfold capTwo depth;omega
  rw [caps,caps r x];omega

theorem nearCap (s : Step r L x y z R p q w) (d : m=p+q+w-27) (h : 1≤m) (v : q≤15) :
    edge r R z≤edge r x L+9900000*m := by
  have k:=levels s;unfold rank at k
  have u:=s.hw;have b:=wide s;have c:=deuce s
  have j : p=14 ∧ q=12 ∧ w=2 ∨ p=13 ∧ q=14 ∧ w=1 ∨
      p-w≤11*m ∧ p-w+2*max 0 (p-q)≤12*m := by omega
  rcases j with ⟨f,g,k⟩|⟨f,g,k⟩|⟨f,g⟩
  · have :=cap12 s f g k;omega
  · have :=cap14 s f g k;omega
  exact capChange s.hr h s.lo s.hi f g

theorem newCap (s : Step r L x y z R p q w) (d : m=p+q+w-27) (h : 1≤m) :
    (3*r-18)*edge r R z-(3*r-18)*edge r x L≤29700000*(r*m+9-q) := by
  have a:=s.hr
  by_cases v : q≤15
  · have :=Int.mul_le_mul_of_nonneg_left (nearCap s d h v) (show 0≤3*r-18 by omega)
    grind
  have :=Int.mul_le_mul_of_nonneg_left (farCap s d h (by omega)) (show 0≤3*r-18 by omega)
  have :=Int.mul_nonneg (show 0≤r-320 by omega) (show 0≤m by omega)
  have :=s.hp;have :=s.hw
  grind

theorem rise (s : Step r L x y z R p q w) (h : 28≤p+q+w) (a : L≤x) :
    price r R z-price r x L≤29700000*(r*(p+q+w-27)+9-q) := by
  by_cases b : z≤R
  · have v:=account s.hr s.lo s.hi (inc s h)
    have u:=newCap s rfl (by omega)
    unfold price;rw [ite_eq_left a,ite_eq_left b];unfold positive;omega
  rw [flip s.hr R z]
  have :=(nonneg s.hr a).2;have :=(nonneg s.hr (show R≤z by omega)).2
  unfold price;rw [ite_eq_left a,ite_eq_left (show R≤z by omega)]
  have hr:=s.hr;have :=s.hp;have :=s.hw
  have := Int.mul_le_mul_of_nonneg_right hr (show 0≤p+q+w-27 by omega)
  omega

theorem start (s : Step r L x y z R p q w) (a : L≤x) :
    price r R z-price r x L≤29700000*(r*(p+q+w-27)+9-q) := by
  by_cases h : 28≤p+q+w
  · exact rise s h a
  by_cases d : p+q+w=27
  · exact neutral s d a
  exact drop s (by omega) a

theorem transfer (s : Step r L x y z R p q w) :
    price r R z-price r x L≤29700000*(r*(p+q+w-27)+9-q) := by
  by_cases a : L≤x
  · exact start s a
  by_cases b : R≤z
  · rw [flip s.hr R z,flip s.hr x L]
    have g:=start s.rev b
    rw [show w+q+p=p+q+w by omega] at g;omega
  have k:=s.lo;have j:=s.hi;have u:=levels s;unfold rank at u
  exact ascent s (by omega) (by omega) (by omega)
end E612.Oriel
