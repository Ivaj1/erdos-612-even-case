import EightRange
namespace E612.Eight
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

private theorem splitRat (x y : Rat) : (x=y) ↔ (x≤y ∧ y≤x) := by grind

def projection (t s gap b u v a d : Rat) : Prop :=
  (gap≤0 ∧ a=u ∧ d=t*u) ∨
  (0≤gap ∧ gap≤b*(t+s) ∧ a*(t+s)=s*u+v ∧ d=t*a) ∨
  (b*(t+s)≤gap ∧ a=u ∧ d=v)

def endSlope (x b u v : Rat) : Prop :=
  (12≤terminal x b+11/2*third x b ∧ u=1/12 ∧ v=1/12) ∨
  (terminal x b+11/2*third x b≤12 ∧ u=1/11 ∧ v=1/11+1/24)

def tilts (x b a d : Rat) : Prop :=
  ∃ i j k l u v, endSlope x b u v ∧
     projection (13/5) (9/5) (guide x b-36/5) (second x b) u v i j ∧
     projection 4 (10/3) (ind x b-20/3) (first b) i j k l ∧
     ((b≤1 ∧ a=k ∧ d=l) ∨ (1≤b ∧ a=k ∧ d=11/4*k))

theorem limits (g : tilts A B a d) :
    0≤a ∧ a≤1/11 ∧ a≤d ∧ d≤4*a ∧ (1<B → 4*d=11*a) ∧
    (B<1 → 3*A<20+10*B → d=4*a) ∧ (B<1 → 5*A<36+9*B → 13*a≤5*d) := by
  rcases g with ⟨i,j,k,l,u,v,e,t,f,z⟩
  have h : u=1/12 ∧ v=1/12 ∨ u=1/11 ∧ v=1/11+1/24 := by unfold endSlope at e;grind
  clear e
  unfold projection at t f
  unfold guide second ind first at *
  simp only [Rat.min_def,Rat.max_def,splitRat] at *
  grind (branches := 2000)

theorem oneLeft (g : tilts A B a d) (ha : 0≤A) (hb : 0≤B) (s : A+B≤12)
    (u : 259/10≤2*A+13*B) (v : 10*B+19/10≤A) : 10*a+2*d≤1 := by
  rcases g with ⟨i,j,k,l,x,y,e,t,f,z⟩
  unfold endSlope terminal third guide second ind first at e
  unfold projection guide second ind first at t
  unfold projection ind first at f
  simp only [Rat.min_def,Rat.max_def,splitRat] at *
  grind (branches := 2000)

theorem oneNext (g : tilts A B a d) (ha : 0≤A) (hb : 0≤B) (s : A+B≤12)
    (u : 239/10≤A+12*B) (v : 9*B+39/10≤2*A) : 9*a+d≤1 := by
  rcases g with ⟨i,j,k,l,x,y,e,t,f,z⟩
  unfold endSlope terminal third guide second ind first at e
  unfold projection guide second ind first at t
  unfold projection ind first at f
  simp only [Rat.min_def,Rat.max_def,splitRat] at *
  grind (branches := 2000)

theorem twoLeft (g : tilts A B a d) (ha : 0≤A) (hb : 0≤B) (s : A+B≤12)
    (u : 599/10≤5*A+15*B) (v : 9*B+39/10≤A) : 9*a+5*d≤2 := by
  rcases g with ⟨i,j,k,l,x,y,e,t,f,z⟩
  unfold endSlope terminal third guide second ind first at e
  unfold projection guide second ind first at t
  unfold projection ind first at f
  simp only [Rat.min_def,Rat.max_def,splitRat] at *
  grind (branches := 2000)

theorem twoNext (g : tilts A B a d) (ha : 0≤A) (hb : 0≤B) (s : A+B≤12)
    (u : 559/10≤4*A+14*B) (v : 8*B+79/10≤2*A) : 8*a+4*d≤2 := by
  rcases g with ⟨i,j,k,l,x,y,e,t,f,z⟩
  unfold endSlope terminal third guide second ind first at e
  unfold projection guide second ind first at t
  unfold projection ind first at f
  simp only [Rat.min_def,Rat.max_def,splitRat] at *
  grind (branches := 2000)
end E612.Eight
