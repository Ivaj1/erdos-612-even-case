import MoorGaps
import MoorPlan
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

theorem mix (v : Fit r b x y p q w) (i : Fit r b d z p q w) (ha : 0≤a) (hn : 0≤n) (hk : k=a+n)
    (hs : 1≤k) : Fit (k*r) (k*b) (a*x+n*d) (a*y+n*z) p q w := by
  obtain ⟨⟨⟨hr,hl,hh⟩,⟨xa,xb,xc,xd,xe⟩,hy⟩,hp,hw,hq,ht,h1,h2,u,v,l⟩:=v
  obtain ⟨⟨_,⟨da,db,dc,dd,de⟩,hz⟩,_,_,_,_,_,_,u',v',l'⟩:=i
  have h : Shift (k*r) (k*b) := by
    have := Int.mul_pos (show 0<k by omega) (show 0<r by omega)
    have := Int.mul_nonneg (show 0≤k by omega) hl
    have := Int.mul_le_mul_of_nonneg_left hh (show 0≤k by omega)
    unfold Shift;grind
  subst k
  refine ⟨⟨h,⟨?_,?_,?_,?_,?_⟩,?_⟩,hp,hw,hq,ht,h1,h2,?_,?_,?_⟩
  · have :=Cliff.pairAdd ha hn xa da;grind
  · have :=Cliff.pairAdd ha hn xb db;grind
  · have :=Cliff.pairAdd ha hn xc dc;grind
  · have :=Cliff.pairAdd ha hn xd dd;grind
  · have :=Cliff.pairAdd ha hn xe de;grind
  · have :=Cliff.pairAdd ha hn hy hz;grind
  · have :=Cliff.pairAdd ha hn u u';grind
  · have :=Cliff.pairAdd ha hn v v';grind
  · intro j
    have :=Cliff.pairAdd ha hn (l j).1 (l' j).1
    have :=Cliff.pairAdd ha hn (l j).2 (l' j).2;grind


theorem between (v : Fit r b x y p q w) (i : Fit r b d z p q w)
    (ha : d≤j) (hn : j<x) : Pay (fee r b (j+1)-fee r b j) (mass r b (j+1)-mass r b j) p q w := by
  have s:=mix v i (show 0≤j-d by omega) (show 0≤x-j by omega)
    (show x-d=j-d+(x-j) by omega) (by omega)
  rw [show (j-d)*x+(x-j)*d=(x-d)*j by grind] at s
  exact payment s (enlarge (by omega) (point v.phase (by have :=i.low.1;omega)
    (by have :=v.low.2.1;omega)))

def Carry (r b x h d l v : Int) :=
  v+1000*(h-l)≤fee r b d-fee r b x ∧ v≤mass r b x-mass r b d

theorem transit (u : Fit r b x y p q w) (o : Fit r b d z p q w)
    (a : d≤x) (e : x-d=k*(2*q-p-w)) (f : z-y=k*(q-p)) :
    Carry r b x (2*x+15*y) d (2*d+15*z) (51000*k*(27-p-q-w)) := by
  have h:=u.hq;have :=u.first;have :=u.top
  have g : 0<2*q-p-w :=by omega
  have j (i : Int) (m : d≤i) (n : i<x) :=between u o m n
  have t:=Cliff.cumulative (fee r b) (s:=2*q-p-w)
    (t:=1000*(51*(p+q+w-27)-2*(q-w)+13*(q-p))) a (fun i m n=>(j i m n).1)
  have w0:=Cliff.cumulative (mass r b) (s:=-(2*q-p-w))
    (t:= -(51000*(27-p-q-w))) a (by
      intro i m n
      rw [Int.mul_neg];have :=(j i m n).2;omega)
  rw [e] at t w0
  have ft : fee r b x-fee r b d≤1000*k*(51*(p+q+w-27)-2*(q-w)+13*(q-p)) := by
    by_cases q0 : fee r b x-fee r b d≤1000*k*(51*(p+q+w-27)-2*(q-w)+13*(q-p))
    · exact q0
    have :=Int.mul_pos (show 0<fee r b x-fee r b d-1000*k*(51*(p+q+w-27)-2*(q-w)+13*(q-p)) by omega) g
    grind
  have mg : 51000*k*(27-p-q-w)≤mass r b x-mass r b d := by
    by_cases q0 : 51000*k*(27-p-q-w)≤mass r b x-mass r b d
    · exact q0
    have :=Int.mul_pos (show 0<51000*k*(27-p-q-w)-(mass r b x-mass r b d) by omega) g
    grind
  unfold Carry
  grind


end E612.Moor
