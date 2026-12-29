import WillowSlope
namespace E612.Willow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
variable {r N E X Y Z B D L u v f g h q j i n m : Int}

def det (q h f g : Int) := h*g-q*f
def top (q h f g : Int) := (g-f)*h*q+(h-q)*g*f
def opposite (s : Site N E B) (f g : Int) :=
  g*s.Z + f*s.Y ≤ g*f*(2*N+B)+g*E

structure Edge (s : Site N E B) (cap : Int) (q h f g : Int) : Prop where
  l : 0<q
  m : q<h
  t : 0<f
  v : f<g
  pay : pair s q h
  take : opposite s f g
  lower : 13*det q h f g ≤ top q h f g
  higher : 1000*top q h f g≤cap*det q h f g

variable {cap : Int}
theorem add (s : Site N E B) (p : Edge s cap q h f g) :
    det q h f g*(s.Y+s.Z)≤top q h f g*(2*N+B)+2*det q h f g*E := by
  obtain ⟨l,m,t,v,a,b,_,_⟩:=p
  unfold pair at a;unfold opposite at b
  have h₁:=Int.mul_le_mul_of_nonneg_left a (show 0≤g-f by omega)
  have h₂:=Int.mul_le_mul_of_nonneg_left b (show 0≤h-q by omega)
  have k₁:=Int.mul_nonneg (show 0≤g-f by omega) (show 0≤q by omega)
  have k₂:=Int.mul_nonneg (show 0≤h-q by omega) (show 0≤f by omega)
  have k₃:=Int.mul_nonneg (Int.add_nonneg k₁ k₂) s.pos
  unfold det top;grind

theorem edge (s : Site N E B) (p : Edge s cap q h f g) :
    (2*13000-2*cap)*N-3000*E≤12000*B := by
  have a:=p.l; have b:=p.m; have c:=p.t;have d:=p.v
  have pos : 0<det q h f g:=by
    have :=Int.mul_pos (show 0<h by omega) (show 0<g-f by omega)
    have :=Int.mul_pos (show 0<h-q by omega) c
    unfold det;grind
  have lo:=p.lower
  have hi:=p.higher
  have i:=s.sum;have j:=s.low
  have h:=add s p
  have u:=Int.mul_le_mul_of_nonneg_left (show 26*N+B-E≤s.Y+s.Z by omega)
    (Int.le_of_lt pos)
  have g:=Int.mul_le_mul_of_nonneg_right hi (Int.le_of_lt s.mass)
  by_cases y : B<0
  · have :=Int.mul_le_mul_of_nonneg_right lo (show 0≤ -B by omega)
    by_cases z : 12000*B<(2*13000-2*cap)*N-3000*E
    · have :=Int.mul_pos pos (show 0<(2*13000-2*cap)*N-3000*E-12000*B by omega)
      grind
    omega
  have :=Int.mul_le_mul_of_nonneg_right lo (Int.le_of_lt s.mass)
  have j1 : (2*13000-2*cap)*N≤0 := by
    by_cases z : 0<(2*13000-2*cap)*N
    · have :=Int.mul_pos pos z;grind
    omega
  have :=s.pos;omega

theorem outer (s : Site N E B) (p : Edge s 13034 q h f g) :
    -57*N≤10000*B := by
  have :=edge s p;have :=s.scale;have :=s.pos;omega

theorem inner (s : Site N E B) (p : Edge s 13072 q h f g) :
    -125*N≤10000*B := by
  have :=edge s p;have :=s.scale;have :=s.pos;omega

end E612.Willow
