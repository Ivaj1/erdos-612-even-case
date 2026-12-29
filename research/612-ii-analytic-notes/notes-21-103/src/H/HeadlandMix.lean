import HeadlandGate
namespace E612.Headland
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Face Aux facesFit Last conic)
open Moor (Finish coords coordsD coordsH coordsZ relabel level)

theorem mix (v : Fit r b x y p q w) (i : Fit r b d z p q w) (ha : 0≤a) (hn : 0≤n) (hk : k=a+n)
    (hs : 1≤k) : Fit (k*r) (k*b) (a*x+n*d) (a*y+n*z) p q w := by
  obtain ⟨⟨⟨hr,hl⟩,⟨xa,xb,xc,xd,xe⟩,hy⟩,hp,hw,hq,ht,h1,h2,u,v,l⟩:=v
  obtain ⟨⟨_,⟨da,db,dc,dd,de⟩,hz⟩,_,_,_,_,_,_,u',v',l'⟩:=i
  have h : Shift (k*r) (k*b) := by
    have := Int.mul_le_mul_of_nonneg_right hs (show 0≤r by omega)
    have := Int.mul_le_mul_of_nonneg_left hl (show 0≤k by omega)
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


theorem between (Q : Rule r b θ) (v : Fit r b x y p q w) (i : Fit r b d z p q w)
    (ha : d≤j) (hn : j<x) : Pay θ (diff Q.fee j) (diff Q.mass j) p q w := by
  have s:=mix v i (show 0≤j-d by omega) (show 0≤x-j by omega)
    (show x-d=j-d+(x-j) by omega) (by omega)
  rw [show (j-d)*x+(x-j)*d=(x-d)*j by grind] at s
  exact Q.small _ _ _ _ _ _ (by omega : 0<x-d) s

def Carry (Q : Rule r b θ) (x h d l v : Int) :=
  v+1000*(h-l)≤Q.fee d-Q.fee x ∧ v≤Q.mass x-Q.mass d

theorem transit (Q : Rule r b θ) (u : Fit r b x y p q w) (o : Fit r b d z p q w)
    (a : d≤x) (e : x-d=k*(2*q-p-w)) (f : z-y=k*(q-p)) :
    Carry Q x (2*x+15*y) d (2*d+15*z) (1000*θ*k*(27-p-q-w)) := by
  have h:=u.hq;have :=u.first;have :=u.top
  have g : 0<2*q-p-w :=by omega
  have j (i : Int) (m : d≤i) (n : i<x) :=between Q u o m n
  have t:=Cliff.cumulative (Q.fee) (s:=2*q-p-w)
    (t:=1000*(θ*(p+q+w-27)-2*(q-w)+13*(q-p))) a (fun i m n=>(j i m n).1)
  have w0:=Cliff.cumulative (Q.mass) (s:=-(2*q-p-w))
    (t:= -(1000*θ*(27-p-q-w))) a (by
      intro i m n
      rw [Int.mul_neg];have :=(j i m n).2;unfold diff at this;omega)
  rw [e] at t w0
  have ft : Q.fee x-Q.fee d≤1000*k*(θ*(p+q+w-27)-2*(q-w)+13*(q-p)) := by
    by_cases q0 : Q.fee x-Q.fee d≤1000*k*(θ*(p+q+w-27)-2*(q-w)+13*(q-p))
    · exact q0
    have :=Int.mul_pos (show 0<Q.fee x-Q.fee d-1000*k*(θ*(p+q+w-27)-2*(q-w)+13*(q-p)) by omega) g
    grind
  have mg : 1000*θ*k*(27-p-q-w)≤Q.mass x-Q.mass d := by
    by_cases q0 : 1000*θ*k*(27-p-q-w)≤Q.mass x-Q.mass d
    · exact q0
    have :=Int.mul_pos (show 0<1000*θ*k*(27-p-q-w)-(Q.mass x-Q.mass d) by omega) g
    grind
  unfold Carry
  grind


end E612.Headland
