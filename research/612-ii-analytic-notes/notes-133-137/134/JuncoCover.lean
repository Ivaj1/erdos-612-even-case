import JuncoThree
namespace E612.Junco
set_option maxHeartbeats 2000000

def source (t : Int) := t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨
   t=17 ∨ t=18 ∨ t=21 ∨ (∃ s : Int, 0≤s ∧ s≤6 ∧ t=19+6*s) ∨
   (∃ s : Int, 0≤s ∧ s≤5 ∧ t=23+6*s) ∨ (∃ s : Int, 0≤s ∧ s≤5 ∧ t=27+6*s)

theorem sources {t : Int} (a : 10≤t) (b : t≤57) (c : t<20 ∨ t%2=1) : source t := by
  by_cases u : t≤18 ∨ t=21
  · unfold source;omega
  have : t%6=1 ∨ t%6=5 ∨ t%6=3 := by omega
  rcases this with h|h|h
  · have x : ∃ s : Int, 0≤s ∧ s≤6 ∧ t=19+6*s := ⟨(t-19)/6,by omega⟩
    simp [source,x]
  · have x : ∃ s : Int, 0≤s ∧ s≤5 ∧ t=23+6*s := ⟨(t-23)/6,by omega⟩
    simp [source,x]
  · have x : ∃ s : Int, 0≤s ∧ s≤5 ∧ t=27+6*s := ⟨(t-27)/6,by omega⟩
    simp [source,x]

theorem coverage (P : Int → Prop) (g : ∀ t,source t → P t)
    (even : ∀ t, P t → P (2*t)) (big : ∀ t,58≤t → P t) (t : Int) (a : 10≤t) : P t := by
  by_cases b : 58≤t
  · exact big t b
  by_cases c : t<20 ∨ t%2=1
  · exact g t (sources a (by omega) c)
  rw [show t=2*(t/2) by omega]
  apply even
  by_cases d : t/2<20 ∨ t/2%2=1
  · exact g _ (sources (by omega) (by omega) d)
  rw [show t/2=2*(t/4) by omega]
  apply even
  exact g _ (sources (by omega) (by omega) (by omega))

theorem twiceCount {r p x k : Int} (e : atMost r p x k) : atMost r (2*p) (2*x) k := by
  unfold atMost at *
  grind

theorem twiceBill (r k p x : Int) : bill r k (2*p) (2*x)=2*bill r k p x := by
  unfold bill
  have : 2*x-(2*r-k)*(2*p)=2*(x-(2*r-k)*p) := by grind
  omega

theorem twiceContact {r p q w x y z k : Int}
    (e : x+bill r k q y+bill r k w z≤p*k) :
    2*x+bill r k (2*q) (2*y)+bill r k (2*w) (2*z)≤2*p*k := by
  rw [twiceBill,twiceBill];grind

end E612.Junco
