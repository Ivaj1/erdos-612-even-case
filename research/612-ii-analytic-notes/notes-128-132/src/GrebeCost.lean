import GrebeRegion
namespace E612.Grebe
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}



def ramp (r A B : Int) := max 0 (3*min A (8*r)-10*B-20*r+20)
def ht (r A B : Int) := 890*(A+4*B)-267*max 0 (A-8*r)+70*ramp r A B

theorem drop (s : Gate r L x y z R p q w) :
    ramp r x L - ramp r R z ≤ max 0 (max (3*(q-w)+10*(q-p)) (10*(q-p))) := by
  have :=s.lo;have :=s.hi;unfold ramp;omega

theorem tight (s : Gate r L x y z R p q w)
    (d : (p=13 ∧ q=11 ∧ w=1) ∨ (p=10 ∧ q=13 ∧ w=1) ∨ (p=9 ∧ q=13 ∧ w=2)) :
    ramp r x L ≤ ramp r R z := by
  have :=s.lo;have :=s.hi;have :=s.hr
  have :=s.t;have :=s.e;have :=s.hl
  unfold ramp
  rcases d with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem outside (s : Gate r L x y z R p q w) (f : 0<speed p q w) (i : 24≤p+q+w) :
    ht r x L-ht r R z≤890*15*(p+q+w-24) ∧
    (54<speed p q w → ht r x L-ht r R z+1157*speed p q w≤890*15*(p+q+w-24)) := by
  have k:=rawLevels s;unfold rank at k
  have :=s.hw;have :=s.hp;have h:=s.hi;have e:=s.lo
  have j:=drop s
  have m:=(movement s f).1;unfold bill change axis at m
  unfold speed ht at *
  by_cases a1 : 54<2*q-p-w
  · clear m;omega
  by_cases a2 : p+q+w≥26
  · clear m;omega
  by_cases a3 : p+q+w=25
  · by_cases a4 : w≥2 ∨ q≥12
    · clear m;omega
    have :=tight s (Or.inl (by omega));omega
  by_cases a5 : 14≤q ∨ 3≤w
  · clear m;omega
  have :=tight s (Or.inr (by omega));omega

theorem inner (s : Gate r L x y z R p q w)
    (d : 5*(R-z)≤28*r) (e : speed p q w≤54) :
    ramp r x L=0 ∧ ramp r R z=0 := by
  have :=s.hi;have :=s.lo;have :=s.hr;have :=s.hz;have :=s.hl
  unfold ramp speed at *;omega

theorem opposite (s : Gate r L x y z R p q w) (e : speed p q w≤0) :
    0≤bill p q w ∧ 6*(p+w-2*q)≤15*bill p q w ∧
    5340*(p+w-2*q)≤890*15*bill p q w+ht r R z-ht r x L := by
  have k:=rawLevels s;unfold rank at k
  have h:=reverseLow s (by unfold speed at e;omega)
  have :=s.hw;have :=s.hp;have v:=s.hi;have j:=s.lo
  have t:=drop s
  unfold axis at h
  unfold speed bill ht at *
  omega

end E612.Grebe
