import Gate
namespace E612.Planar
open Seams Center Drift
set_option maxHeartbeats 5000000
variable {r L x y z R p q w m H : Int}
def guard (p q w : Int) :=
  max 0 (p*(2*(2*q-27)+9-p)+max 0 ((p-q)*(p+q-w)))+1
def side (r p q A B : Int) := p*(B+(2*q-27)*(r-2))-(q-p)*A

theorem both (s : Step r L x y z R p q w) :
    0<side r p q x L + guard p q w ∧ 0<side r p q R z + guard p q w := by
  have h := s.first
  have hh := s.triple
  have hl := s.left
  have hr := s.right
  have t : 0≤side r p q x L+p*(2*(2*q-27)+9-p) := by
    have := congrArg (fun k => p*k) hh
    have := congrArg (fun k => p*k) hl
    unfold side
    grind
  have j : side r p q R z=side r p q x L+(q-p)*(p+q-w) := by
    have := congrArg (fun k => p*k) hl
    have := congrArg (fun k => (q-p)*k) hr
    unfold side
    grind
  unfold guard
  rw [show (p-q)*(p+q-w)= -((q-p)*(p+q-w)) by grind]
  omega

theorem rays (s : Step r L x y z R p q w) (hr : H≤r-2) (hh : 1≤H) :
    (0<H*side r p q x L + (r-2)*guard p q w ∧
     0<H*side r p q R z + (r-2)*guard p q w) ∧
    (0<H*side r w q z R + (r-2)*guard w q p ∧
     0<H*side r w q L x + (r-2)*guard w q p) := by
  have u (v c : Int) (h : 0<v+c) (k : 0≤c) : 0<H*v+(r-2)*c := by
    have := Int.mul_pos hh h
    have := nn (show 0≤r-2-H by omega) k
    grind
  have i := both s
  have j := both (flip s)
  exact ⟨⟨u _ _ i.1 (by unfold guard; omega),u _ _ i.2 (by unfold guard; omega)⟩,
    ⟨u _ _ j.1 (by unfold guard; omega),u _ _ j.2 (by unfold guard; omega)⟩⟩

def inside (r A B : Int) :=
  A+B≤14*(r-2) ∧ 2*A+B≤27*(r-2) ∧ A+2*B≤27*(r-2)

theorem inner (s : Step r L x y z R p q w) (hr : 71≤r) (b : p+q+w≤27) :
    inside r x L := by
  have := Sector.sum67 s b hr
  have := s.hx
  have := s.hL
  unfold inside
  omega

theorem exterior (s : Step r L x y z R p q w) (hr : 71≤r)
    (h : ¬inside r x L ∨ ¬inside r R z) :
    0≤cost r p q w := by
  have := s.hp
  have := s.hw
  have b : 1≤p+q+w-27 := by
    apply Classical.byContradiction
    intro k
    have := inner s hr (by omega)
    have f := inner (flip s) hr (by omega)
    unfold inside at *
    omega
  have := nn (show 0≤r-1 by omega) (show 0≤p+q+w-28 by omega)
  unfold cost; grind

def box (p q w : Int) :=
  let m := p+q+w-27
  (-11:Int)≤m ∧ 9≤q ∧ (q=9 → 8≤m) ∧ (q=10 → 4≤m) ∧
  (q=11 → 2≤m) ∧ (q≤13 → 1≤m)

theorem small (s : Step r L x y z R p q w) (b : p+q+w-27≤14) : box p q w := by
  have := (sum_pair s).1
  have := s.hp
  have := s.hw
  have f := minimum_cap s
  unfold box; dsimp
  by_cases k : 1≤p+q+w-27
  · have := low s rfl k
    omega
  omega

def crude (a b : Int) := min (-19*a) (49*a)+min (-19*b) (49*b)
theorem tail (s : Step r L x y z R p q w) (b : 15≤p+q+w-27) (hh : 498≤H) :
    0≤H*crude (q-w) (q-p)+100*(H*(p+q+w-27)-max 0 (q-9)) := by
  have := (sum_pair s).1
  have := s.hp
  have := s.hw
  have t : 100*max 0 (q-9)≤498*(crude (q-w) (q-p)+100*(p+q+w-27)) := by
    unfold crude; omega
  have := nn (show 0≤H-498 by omega)
    (show 0≤crude (q-w) (q-p)+100*(p+q+w-27) by omega)
  grind
end E612.Planar
