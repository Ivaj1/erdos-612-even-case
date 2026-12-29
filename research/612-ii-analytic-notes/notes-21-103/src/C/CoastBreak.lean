import CoastFinish
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} {P : Price}


theorem first (h : band r k c) (s : small r K P) :
    skew P (70106*k) (7141*k)-skew P (131609*k+12*c) (6782*k+c)≤2*K*(3367*k+c) := by
  have h1 := series s (row1 h)
  have h2 := series s (row2 h)
  have h3 := series s (row3 h)
  have h4 := series s (row4 h)
  have h5 := series s (row5 h)
  grind

theorem last (h : band r k c) (s : small r K P) :
    skew P (21169*k) (21169*k)-skew P (58206*k) (1*k)≤ -(2*K*(5762*k)) := by
  have h7 := series s (row7 h)
  have h8 := series s (row8 h)
  have h9 := series s (row9 h)
  have h10 := series s (row10 h)
  have h11 := series s (row11 h)
  have h12 := series s (row12 h)
  have h13 := series s (row13 h)
  have h14 := series s (row14 h)
  have h15 := series s (row15 h)
  have h16 := series s (row16 h)
  have h17 := series s (row17 h)
  have h18 := series s (row18 h)
  have h19 := series s (row19 h)
  have h20 := series s (row20 h)
  have h21 := series s (row21 h)
  grind

theorem demand (h : band r k c) (hk : 0<K) (b : bank r K P) (s : small r K P) :
    2*K*(2395*k-c) ≤ skew P (58206*k) k-skew P (70106*k) (7141*k) := by
  have i := first h s
  have l := last h s
  have a : skew P (21169*k) (21169*k)=0 := by unfold skew;omega
  obtain ⟨x,y,z,e⟩ := shore h
  have t := starts b hk (by unfold band at h;omega) x y z e
  rw [Int.one_mul] at l
  grind

theorem strictDemand (h : band r k c) (hk : 0<K) (b : bank r K P) (s : small r K P) :
    2*K*(2380*k) < skew P (58206*k) k-skew P (70106*k) (7141*k) := by
  have g := demand h hk b s
  have := adjust h
  have j := Int.mul_lt_mul_of_pos_left
    (show 2380*k < 2395*k-c by unfold band at h;omega) (show 0<2*K by omega)
  omega

def flat (r K : Int) (P : Price) : Prop :=
  ∀ {x L n : Int}, 0<n → 1≤x-10*n → 1≤L-6*n → full r x L → full r (x-10*n) (L-6*n) →
   skew P (x-10*n) (L-6*n)-skew P x L ≤ 2*K*(2*n)

theorem distant (h : band r k c) :
    1≤58206*k ∧ 1≤k ∧ full r (70106*k) (7141*k) ∧ full r (58206*k) k ∧
    70106*k+7141*k+9<8*r := by
  unfold band at h;unfold full;omega

theorem impossible (h : band r k c) (hk : 0<K) (b : bank r K P) (s : small r K P)
    (f : flat r K P) : False := by
  have ht := strictDemand h hk b s
  obtain ⟨x,y,j,l,_⟩ := distant h
  have a := f (n:=1190*k) (by omega) (by omega) (by omega) j (by unfold full at *; omega)
  rw [show 70106*k-10*(1190*k)=58206*k by omega,show 7141*k-6*(1190*k)=k by omega,
    show 2*(1190*k)=2380*k by omega] at a
  omega

theorem lipsFlat (f : lips r K P) : flat r K P := by
  intro x L n hn ax al i j
  have hx : 1≤x := by omega
  have hl : 1≤L := by omega
  obtain ⟨a,b,H,hH,hv,_,u⟩ := f hx hl ax al i j
  obtain ⟨e,g,G,hG,_,hw,v⟩ := f al ax hl hx (by unfold full at *;omega) (by unfold full at *;omega)
  have u1 := Int.mul_le_mul_of_nonneg_right hv.2.1 (show 0≤2*n by omega)
  have v1 := Int.mul_le_mul_of_nonneg_right hw.2.1 (show 0≤2*n by omega)
  have t : P (x-10*n) (L-6*n)-P x L ≤ K*(2*n) := by
    apply Int.le_of_mul_le_mul_left (a:=H) _ hH
    grind
  have t' : P L x-P (L-6*n) (x-10*n) ≤ K*(2*n) := by
    apply Int.le_of_mul_le_mul_left (a:=G) _ hG
    grind
  unfold skew
  grind

theorem exclude (h : band r k c) (hk : 0<K) (b : bank r K P) (s : small r K P)
    (f : lips r K P) : False :=
  impossible h hk b s (lipsFlat f)

theorem excludeLarge (hr : 10000000≤r) (hk : 0<K) (b : bank r K P) (s : small r K P)
    (f : lips r K P) : False := by
  obtain ⟨k,c,h⟩ := existsBand hr
  exact exclude h hk b s f

theorem excludeMultiples (k : Int) (hk' : 1≤k) (hk : 0<K) (b : bank (10000*k) K P)
    (s : small (10000*k) K P) (f : lips (10000*k) K P) : False :=
  exclude (k:=k) (c:=-1) (by unfold band;omega) hk b s f

end E612.Coast
