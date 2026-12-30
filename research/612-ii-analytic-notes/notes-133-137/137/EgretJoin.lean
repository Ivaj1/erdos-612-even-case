import EgretFlow
namespace E612.Egret
set_option maxHeartbeats 4000000
variable {a D E J H U V p q k z : Int}

def segment (a D H E J k : Int) :=
  E-D≤2*k-6 ∧ 11*(E-D)≤14*k ∧ (E-D-k)%3=0 ∧
  160*(E-D)≤J-H+400*k ∧ 20*(track a D-track a E)≤J-H+400*k

theorem append (c : segment a D H U V p) (d : segment a U V E J q) :
    segment a D H E J (p+q) := by unfold segment at *;omega

theorem arc (s : segment a D (20*H) E (20*J) k) :
    E-D≤2*k-6 ∧ 11*(E-D)≤14*k ∧ (E-D-k)%3=0 ∧
    H≤J+20*k-max (8*(E-D)) (track a D-track a E) := by unfold segment at *;omega

theorem forward (s : segment a D (20*H) E (20*J) k) :
    E+k≤D+3*k-6 ∧ (E-D-k)%3=0 ∧
    H+track a D≤J+track a E+20*k := by
  have :=arc s;omega

theorem positive {r L x y z R p q w : Int} (s : Gate r L x y z R p q w)
    (ha : a≤r) (m : k=p+q+w-21) (h : 1≤k) :
    segment a (x-L) (ht r x L) (R-z) (ht r R z) k := by
  have :=travel s ha m h rfl rfl
  unfold segment;omega
end E612.Egret
