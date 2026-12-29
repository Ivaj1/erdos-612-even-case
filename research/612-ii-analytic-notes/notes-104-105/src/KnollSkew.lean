import CrestMain
namespace E612.Knoll
open E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}
variable {n₀ v₀ h₀ h k l o s u : Int}

def skew (P : Cost) (a b : Int) := P a b-P b a
def bend (P : Cost) (x y : Int) := skew P 1 y-skew P x y-skew P 1 x

theorem cell (h : Range r t)
    (l : width r t L) (v : width r t x) (b : width r t R) (f : 1≤p)
    (c : x≤r*p) (e : L+x+R=t*(3*r-1)+p) :
    arc r t L x x R (x-r*t) := by
  have :=h.hr
  have m : Beach.ceil r x≤p := by
    have q:=(ceil_spec v.1 (show 1≤r by omega)).2.1
    by_cases z : p<num x r
    · have :=Int.mul_le_mul_of_nonneg_right (show p≤num x r-1 by omega) (show 0≤r by omega)
      grind
    unfold Beach.ceil;omega
  exact seatOne h v l b (by omega)

theorem diagonal (h : Range r t) (v : fits r t W) (px : width r t x)
    (py : width r t y) (e : x+y=t*(3*r-1)) (sm : y≤r*x) :
    t+x-2≤skew W 1 y-skew W x y+skew W 1 x := by
  have :=h.hr
  have w : width r t 1 :=⟨by decide,by have :=degree h;omega⟩
  have a:=cell h px w py (p:=1) (by decide) (by omega) (by omega)
  have f:=cell h px py px px.1 sm (by omega)
  have :=v _ _ _ _ _ a
  have :=v _ _ _ _ _ (turn a)
  have :=v _ _ _ _ _ f
  unfold skew;grind

theorem triangle (h : Range r t) (v : alternating r t W)
    (u : arc r t 1 x x 1 b)
    (e : x+y=t*(3*r-1)) (py : width r t y) (sm : y≤r*x) :
    t+x-2-2*b≤bend W x y := by
  have g:=test.mpr v
  have q:=diagonal h g (ends u).1 py e sm
  have a:=g _ _ _ _ _ u
  unfold bend skew at *;omega

theorem zeroBend (F G : Int → Int) (x y : Int) :
    bend (fun a b=>F b-G a) x y=0 := by simp [bend,skew];omega

theorem triple (h : Range r t)
    (ll : width r t L) (rr : width r t R)
    (wx : width r t x) (wy : width r t y) (wz : width r t z)
    (pp : 1≤p) (pq : 1≤q) (pu : 1≤u)
    (cx : x≤k*p) (cy : y≤(2*r-k)*q) (cz : z≤k*u)
    (kl : 1≤k) (kh : k≤r)
    (e₁ : L+x+y=t*(3*r-1)+p)
    (e₂ : x+y+z=t*(3*r-1)+q)
    (e₃ : y+z+R=t*(3*r-1)+u) :
    arc r t L x z R (q-t) := by
  obtain ⟨J,f,g,a,b⟩:=mkPoint h wx pp cx (by omega)
  obtain ⟨K,i,j,c,d⟩:=mkPoint h wy pq cy (by omega)
  obtain ⟨M,l,m,w,s⟩:=mkPoint h wz pu cz (by omega)
  have el:=one h ll (show L≤L by omega)
  have er:=one h rr (show R≤R by omega)
  have v₁:=exactEdge f el.1 i (by have :=el.2;omega) (by omega)
    (by simp only [fill];omega)
  have v₂:=exactEdge i f l (by omega) (by omega) (by omega)
  have v₃:=exactEdge l i er.1 (by omega) (by have :=er.2;omega)
    (by simp only [fill];omega)
  exact ⟨ll,rr,fill L L,J,M,fill R R,[J,K,M],rfl,g,m,rfl,⟨f,by omega⟩,
    ⟨l,by omega⟩,by simp,⟨rfl,_,v₁,rfl,_,v₂,rfl,_,v₃,rfl,rfl⟩,by simp [fee];grind⟩
end E612.Knoll
