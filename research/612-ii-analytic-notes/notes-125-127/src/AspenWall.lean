import MyrtleSmall
import HalfCore
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}

def shell (r A B : Int) :=
  max 0 (max (33*(12*r-14-A-B)) (max (36*(12*r-14-A-B)-8*r) (36*(12*r-14-A-B)-45*B)))
def roof (r A B : Int) := (r-4)*shell r A B

theorem reach (s : Gate r L x y z R p q w) (t0 : 25≤p+q+w) :
    shell r R z-shell r x L≤396*(p+q+w-24) ∧
    196*(shell r R z-shell r x L)≤396*(200*(p+q+w-24)+8-q) := by
  have h:=rawLevels s;unfold rank at h
  have a:=s.lo;have b:=s.hi;have f:=s.hp;have g:=s.hw;have hr:=s.hr
  have c1 : 33*(p-w)≤396*(p+q+w-24) ∧
    196*33*(p-w)≤396*(200*(p+q+w-24)+8-q) ∧ 0≤200*(p+q+w-24)+8-q := by omega
  by_cases e : q=11 ∧ (p=13 ∧ w=1 ∨ p=12 ∧ w=2)
  · have t:=s.t;have k:=s.e;have m:=s.f;have l:=s.start;have n:=s.edge
    rcases e with ⟨rfl, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> unfold shell <;> omega
  have c2 : 36*(p-w)≤396*(p+q+w-24) ∧
    196*36*(p-w)≤396*(200*(p+q+w-24)+8-q) ∧
    36*(p-w)-45*(q-p)≤396*(p+q+w-24) ∧
    196*(36*(p-w)-45*(q-p))≤396*(200*(p+q+w-24)+8-q) := by omega
  clear h
  unfold shell;omega

theorem slide (s : Gate r L x y z R p q w) (v : 25≤p+q+w) :
    roof r R z-roof r x L≤396*Harbor.cost 8 r p q w := by
  obtain ⟨j,k⟩:=reach s v
  have b:=Int.mul_le_mul_of_nonneg_left j (show 0≤r-200 by have :=s.hr;omega)
  unfold roof Harbor.cost;grind

theorem extent (s : Gate r L x y z R p q w) (t0 : p+q+w≤24) :
    x≤10*r ∧ x+L≤11*r ∧ (x≤7*r ∨ 3*x≤20*r+10*L ∨ 5*x≤36*r+9*L) := by
  obtain ⟨hq,hw,hp,xx,_,e⟩:=rawSize s t0
  have v:=s.e;have t:=s.t;have a:=s.lo;have h:=s.hr;have l:=s.hl
  have :=Int.mul_le_mul_of_nonneg_right (show p≤10 by omega) (show 0≤r by omega)
  refine ⟨by omega,e,?_⟩
  by_cases k : p≤7
  · have :=Int.mul_le_mul_of_nonneg_right k (show 0≤r by omega)
    omega
  have j : q=13 ∨ q=14 ∨ q=15 := by omega
  have g : p=8 ∨ p=9 ∨ p=10 := by omega
  rcases j with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> omega

def width (A B : Int) := 10000*(A-B)
def axis (r A B : Int) := 10000*(A+4*B)-3000*max 0 (A-8*r)
def bend (r d : Int) := min (3900*d) (min (3000*d+12600000*r) (1800*d+46200000*r))
def alt (r A B : Int) := axis r A B + bend r (width A B)/3000

theorem exactAlt (r A B : Int) :
    3000*alt r A B = 3000*axis r A B+bend r (width A B) := by
  unfold alt bend width;omega
theorem limits (hr : 200≤r) (h : 0<B) (j : B≤A) :
    0≤width A B ∧ 0≤alt r A B := by
  have :=exactAlt r A B
  unfold axis width bend at *;omega

end E612.Aspen
