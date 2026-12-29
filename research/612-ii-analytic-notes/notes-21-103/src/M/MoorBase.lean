import CliffBand
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

def Shift (r b : Int) := 1≤r ∧ 0≤b ∧ b≤7*r
def Floor (r b x h : Int) :=
  0≤x ∧ x≤8500*r ∧ 52000*r*25-114*x≤25*(h-1000*b) ∧
  1238000*r-70*x≤27*(h-1000*b) ∧ 29000*r≤h-1000*b
def Touch (r b x h : Int) :=
  25*(h-1000*b)≤52000*r*25-114*x ∨ 27*(h-1000*b)≤1238000*r-70*x ∨
    h-1000*b≤29000*r

structure Cut (r b x y : Int) : Prop where
  phase : Shift r b
  low : Floor r b x (2*x+15*y)
  pos : 0≤y

structure Fit (r b x y p q w : Int)  : Prop extends Cut r b x y where
  hp : 1≤p
  hw : 1≤w
  hq : 11≤q
  top : p+q+w≤30
  first : q=11 → 29≤p+q+w
  second : q≤13 → 28≤p+q+w
  left : q*(x+y)≤p*(x+2*y+1000*r*(2*q-27))+100*r
  right : q*y≤w*(x+2*y+1000*r*(2*q-27))+100*r
  tight : p+q+w≤27 →
    q*(x+y)≤p*(x+2*y+1000*r*(2*q-27))+2*r ∧
    q*y≤w*(x+2*y+1000*r*(2*q-27))+2*r


theorem view (t : Fit r b x y p q w) : Cliff.Fit r (-2*r) x y p q w := by
  obtain ⟨⟨⟨_,_,_⟩,s,v⟩,hp,hw,hq,ht,h1,h2,l,j,m⟩:=t
  unfold Floor at s
  exact ⟨⟨by unfold Cliff.Shift;omega,by unfold Cliff.Floor;omega,v⟩,hp,hw,hq,ht,h1,h2,l,j,m⟩

def Pay (f g p q w : Int) :=
  f*(2*q-p-w)≤1000*(51*(p+q+w-27)-2*(q-w)+13*(q-p)) ∧
  51000*(27-p-q-w)≤g*(2*q-p-w)

structure Standard (r b x f g : Int) : Prop where
  range : 0≤f ∧ f≤3600 ∧ 0≤g ∧ g≤2685
  calm : 2300*r≤x → f≤3000
  mid : 3936*r+97*b≤x → f≤2000
  last : 5643*r+131*b≤x → f≤1000
  a5 : 324*r+46*b≤x → x<989*r-26*b → f≤2420 ∧ 2685≤g
  a4 : 1736*r+66*b≤x → x<2319*r-8*b → f≤1630 ∧ 2685≤g
  a3 : 3215*r+104*b≤x → x<3751*r → f≤840 ∧ 2685≤g
  a2 : 5145*r+136*b≤x → x<5251*r → f≤50 ∧ 2685≤g
  b5 : x<502*r → f≤2420 ∧ 2320≤g
  b4 : 1031*r+71*b≤x → x<1956*r-32*b → f≤2500 ∧ 2320≤g
  b3 : 2666*r+90*b≤x → x<3445*r-15*b → f≤1810 ∧ 2320≤g
  b2 : 4701*r+140*b≤x → x<5001*r → f≤1130 ∧ 2320≤g
  c4 : x<1201*r-52*b → f≤2500 ∧ 2040≤g
  c3 : 2193*r+93*b≤x → x<2800*r-37*b → f≤2560 ∧ 2040≤g
  c2 : 4303*r+144*b≤x → x<4387*r → f≤1960 ∧ 2040≤g

theorem enlarge (k0 : 0<k) (c : Standard r b x f g) :
    Standard (k*r) (k*b) (k*x) f g := by
  have e (i j : Int) : (k*i≤k*j) ↔ i≤j := by
    constructor
    · intro v;by_cases a : j<i
      · have := Int.mul_pos k0 (show 0<i-j by omega);grind
      omega
    · intro v;exact Int.mul_le_mul_of_nonneg_left v (by omega)
  have h (i j : Int) : (k*i<k*j) ↔ i<j := by have :=e j i;omega
  constructor
  all_goals
    try simp only [show ∀ z : Int, z*(k*r)=k*(z*r) from fun z=>by grind,
      show ∀ z : Int, z*(k*b)=k*(z*b) from fun z=>by grind,
      ←Int.mul_add,←Int.mul_sub,e,h]
    first | exact c.range | exact c.calm | exact c.mid | exact c.last | exact c.a5 | exact c.a4 | exact c.a3 | exact c.a2 | exact c.b5 | exact c.b4 | exact c.b3 | exact c.b2 | exact c.c4 | exact c.c3 | exact c.c2

end E612.Moor
