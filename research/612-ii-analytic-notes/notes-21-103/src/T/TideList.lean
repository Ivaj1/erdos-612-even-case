import TideCycle
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}


def rare (p q w : Int) :=
   8≤q ∧ q≤26 ∧ 28≤p+q+w ∧ p+q+w≤47 ∧
     (q≤13 ∨ p+q+w≤32) ∧ (q≤21 ∨ p+q+w≤29)

theorem locate (s : Step r L x y z R p q w) (h : ¬Allowed r p q w) : rare p q w := by
  have hr := s.hr;have hp:=s.hp;have hw:=s.hw
  have f := low s
  have d : 28≤p+q+w := by
    apply Classical.byContradiction; intro i;exact h (Or.inl (by omega))
  apply Classical.byContradiction; intro n
  unfold rare at n
  apply h;right;constructor
  · have v : 0≤4*(p+q+w-27)-max (p-w) (w-p) := by omega
    have := Int.mul_nonneg (show 0≤r-16 by omega) v
    have l : 0≤64*(p+q+w-27)+36-4*q-15*max (p-w) (w-p) := by omega
    unfold cost;grind
  omega

variable {a u : Harbor.Seq} {n : Nat}
theorem obstruction (hr : 16≤r) (s : Harbor.Word 9 r a u) (d : Cycle.Period n a) (c : Cycle.Period n u)
    (loss : Cycle.sum n (Harbor.widths a)<(n:Rat)*9*r) :
    ∃ i, Harbor.mark 9 r a i ∧ Harbor.mark 9 r a (i+3) ∧
    rare (u (i+1)) (u (i+2)) (u (i+3)) ∧ ¬pass r (u (i+1)) (u (i+2)) (u (i+3)) := by
  apply Classical.byContradiction; intro no
  have all : Focus r a u := by
    intro i l f
    apply Classical.byContradiction; intro ban
    have j := Harbor.pair s i
    have k := Harbor.pair s (i+1)
    have t := s.triple i
    have b := s.triple (i+1)
    have v := s.triple (i+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at b k v
    have z := locate (r:=r) (L:=a i) (x:=a (i+1)) (y:=a (i+2)) (z:=a (i+3))
      (R:=a (i+4)) (p:=u (i+1)) (q:=u (i+2)) (w:=u (i+3))
      ⟨hr,s.ha i,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),by omega,
       by omega,by omega,j,by grind,l,f⟩ ban
    exact no ⟨i,l,f,z,fun hh => ban (Or.inr hh)⟩
  have := mean hr s d c all
  grind
end E612.Tide
