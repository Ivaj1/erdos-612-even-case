import QuoinArc
namespace E612.Quoin
open Large HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}

structure Range (r t : Int) : Prop where
  hr : 2≤r
  ht : 1≤t
theorem degree (h : Range r t) : 5≤t*(3*r-1) := by
  have :=Int.mul_le_mul_of_nonneg_right h.ht (show 0≤3*r-1 by have :=h.hr;omega)
  have :=h.hr;omega

def fill (x y : Int) : Pt := ⟨x,y,1⟩
theorem one (h : Range r t) (w : width r t x) (g : x≤y) :
    side r t (fill x y) := by
  have :=h.hr;unfold width at w
  simp only [side,Good,fill,Int.one_mul,Int.sub_self,Int.zero_mul];omega
theorem seat (h : Range r t) (w : width r t x) (e : 1≤y) (u : x≤(2*r-1)*y) :
    Good r t ⟨x,y,num x y⟩ ∧ num x y<2*r := by
  have b : num x y≤2*r-1 := by
    have :=(ceil_spec w.1 e).2.1
    by_cases q : 2*r≤num x y
    · have :=Int.mul_le_mul_of_nonneg_right (show 2*r-1≤num x y-1 by omega) (show 0≤y by omega)
      omega
    omega
  exact ⟨basic w.1 e w.2 (by omega),by omega⟩

structure Cover (r t L x z R f : Int) : Prop where
  low : 1≤t*(3*r-1)+f
  top : f≤t*(3*r-1)
  left : 0≤x+f
  right : 0≤z+f
  room : 1≤R+f+L
  mid : t*(3*r-1)+f≤(2*r-1)*(R+f+L)

theorem reserve (h : Range r t) (p : ¬Counter r t) (a : arc r t L x z R b)
    (u : Cover r t L x z R f) : t-L-R-f≤b := by
  obtain ⟨l,w,A,X,Z,B,s,a0,x0,z0,b0,v,q,k,g,e⟩:=a
  have m:=one h w (show R≤R+z+f by have :=u.right;omega)
  have j:=one h l (show L≤L+x+f by have :=u.left;omega)
  obtain ⟨y,y0⟩:=seat h (show width r t (t*(3*r-1)+f) from
    ⟨u.low,by have :=u.top;omega⟩) u.room u.mid
  have o:=h.hr
  have al:=reLeft (B:=fill L (L+x+f)) ⟨a0,.inr ⟨v.2,j⟩⟩ g k
  have ar:=reRight (B:=fill R (R+z+f)) ⟨b0,.inr ⟨q.2,m⟩⟩ al k
  have q0:=q.2;have v0:=v.2
  have i0:=exactEdge m.1 q.1 y (by simp only [fill];omega) (by simp only [fill];omega)
    (by simp only [fill];omega)
  have i1:=exactEdge y m.1 j.1 (by simp only [fill];omega) (by simp only [fill];omega)
    (by simp only [fill];omega)
  have i2:=exactEdge j.1 y v.1 (by simp only [fill];omega) (by simp only [fill];omega)
    (by simp only [fill];omega)
  let Y : Pt:=⟨t*(3*r-1)+f,R+f+L,num (t*(3*r-1)+f) (R+f+L)⟩
  have b1 : Scan r t Z (fill R (R+z+f)) [fill R (R+z+f),Y,fill L (L+x+f)] (fill L (L+x+f)) X :=
    ⟨rfl,Y,i0,rfl,_,i1,rfl,_,i2,rfl,rfl⟩
  have t0:=noClosed p (ar.cat b1) (by simp)
  rw [cat,e] at t0
  simp [fee,fill,Y] at t0;grind
end E612.Quoin
