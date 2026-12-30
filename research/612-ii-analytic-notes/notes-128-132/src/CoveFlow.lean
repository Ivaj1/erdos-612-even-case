import CoveSlide
namespace E612.Cove
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}


def speed (p q w : Int) := 2*q-p-w
def drop (p q w : Int) := (q-w)-5*(q-p)
def drain (p q w : Int) := max 0 (max (600*speed p q w) (155*(2*(q-w)+9*(q-p))))
def depth (r A B : Int) := max 0 (5050*(r-1)-1000*(A-B))

theorem ease (s : Gate r L x y z R p q w) :
    coat r x L - coat r R z ≤ drain p q w ∧
    ridge r R z - ridge r x L ≤ max 0 (4*(w-p)) := by
  have :=s.hi;have :=s.lo;unfold coat drain speed ridge;omega

theorem fees (s : Gate r L x y z R p q w) (m0 : 1≤m) (em : m=p+q+w-21)
    (c : 0<speed p q w) :
    (1000*drop p q w+drain p q w+150*max 0 (4*(w-p))+1000*speed p q w≤20000*m) ∨
    (m=1 ∧ ((q=9 ∧ w≤2) ∨ (q=10 ∧ w=1))) ∨
    (m=1 ∧ p=10 ∧ ((q=10 ∧ w=2) ∨ (q=11 ∧ w=1))) := by
  have h:=rawLevels s;unfold rank at h
  have a:=s.hp;have b:=s.hw
  unfold drain drop speed at *
  by_cases z : m≥2
  · left;omega
  by_cases j : q≤11
  · omega
  left;omega

theorem back (s : Gate r L x y z R p q w) (c : speed p q w≤0) :
    0≤8*speed p q w+20*(p+q+w-21) ∧
    height r x L - height r R z≤8000*speed p q w+20000*(p+q+w-21) := by
  have h:=rawLevels s;unfold rank at h
  have a:=s.hp;have b:=s.hw;have :=s.hi; have :=s.lo
  have k:=ease s
  unfold height drain speed at *
  omega

theorem supply (s : Gate r L x y z R p q w) (m0 : 1≤p+q+w-21)
    (c : 0<speed p q w) :
    height r x L - height r R z + min (1000*speed p q w) (depth r R z)
      ≤20000*(p+q+w-21) := by
  have h:=ease s
  have :=s.hi;have :=s.lo;have :=s.hp;have :=s.hw
  rcases fees s m0 rfl c with a|⟨b,d⟩|⟨b,e,d⟩
  · unfold height drop at *;omega
  · have g:=special s (by omega) (by omega) (by omega)
    have e : depth r R z=0 := by unfold depth;omega
    have k : q=9 → ridge r x L - ridge r R z = 4*(p-w) := by
      intro t;have :=g.2 t;unfold ridge;omega
    unfold height drain speed at *
    omega
  · have v : coat r x L+min (1000*speed p q w) (depth r R z) ≤
        coat r R z + 1000*speed p q w := by
      by_cases i : 0<depth r R z
      · unfold depth speed coat at *;omega
      unfold drain speed at *;omega
    unfold height speed at *
    omega

end E612.Cove
