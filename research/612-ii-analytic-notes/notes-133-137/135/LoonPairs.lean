import LoonStart
namespace E612.Loon
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}


theorem faces (a : Gate r L x y z R p q w) :
    (q-p)*(x-L)+(q-2*p)*L+p*(14+p-2*q)≤(r-1)*p*(2*q-21) ∧
    (q-p)*(R-z)+(q-2*p)*z+p*(14+p-2*q)+(q-p)*(q-w+p)≤(r-1)*p*(2*q-21) ∧
    -w*(x-L)+(q-2*w)*L+w*(14+p-2*q)+q*(q-p)≤(r-1)*w*(2*q-21) ∧
    -w*(R-z)+(q-2*w)*z+w*(14+p-2*q)+q*(q-p)-(q-w)*(q-p+w)≤(r-1)*w*(2*q-21) := by
  have b:=a.e;have c:=a.f
  rw [a.lo, a.hi]
  have t : y = 21*r-7+q-x-z := by have :=a.t;omega
  rw [t] at b c
  grind

theorem segment (a : Gate r L x y z R p q w) (n : p+q+w≤21) :
    (20*(x-L)≤101*(r-1) → height r x L=1000*(x+5*L)) ∧
    (20*(R-z)≤101*(r-1) → height r R z=1000*(R+5*z)) ∧
    (20*(R-z)≤101*(r-1) → 101*(r-1)≤20*(x-L) →
      height r x L-1000*(x+5*L)≤600*(x-L)-3030*(r-1) ∧
      (height r x L≤1000*(x+5*L) ∨ 3*speed p q w≤ -5*drop p q w)) := by
  have t:=calm a n
  have u : coat r x L=0 ∨ 3*speed p q w≤ -5*drop p q w := by
    by_cases h : p+q+w=21
    · have :=zero a h;omega
    have :=plain a (by omega);omega
  unfold height coat at *
  omega

theorem outward {u b v s : Rat} (z : 0≤v) (ok : u≤0 ∨ 3*s≤5*b)
    (d : u≤3/5*(s*v)) (a : 0≤b) : u≤b*v := by
  rcases ok with o|o
  · have :=Rat.mul_nonneg a z;grind
  have :=Rat.mul_le_mul_of_nonneg_right o z;grind
end E612.Loon
