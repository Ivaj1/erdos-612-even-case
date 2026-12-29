import JuniperEnd
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
theorem oneMore (H : Range r t) (g : width r t x)
    (p : 1≤n) (v : x≤r*n) : side r t ⟨x,n,num x n⟩ := by
  have :=(ceil_spec g.1 p).2.1
  have k : num x n≤r := by
    by_cases e : r<num x n
    · have :=Int.mul_le_mul_of_nonneg_right (show r≤num x n-1 by omega) (show 0≤n by omega)
      omega
    omega
  exact ⟨basic g.1 p g.2 (by have :=H.hr;omega),k⟩

theorem single (H : Range r t) (v : width r t a) (g : width r t x)
    (l : width r t b) (e : a+x+b=t*(3*r-1)+n) (p : 1≤n) (w : x≤r*n) :
    arc r t a x x b (x-t*r) := by
  let A:=fill a a
  let B:=fill b b
  let X : Pt:=⟨x,n,num x n⟩
  have k : side r t X:=oneMore H g p w
  have c : Check r t A X B := by
    have :=k.2;have :=H.hr
    refine ⟨k.1,e,?_⟩
    rw [Good.zero (one H v (Int.le_refl _)).1 (by change X.k+1≤2*r;omega),
        Good.zero (one H l (Int.le_refl _)).1 (by change X.k+1≤2*r;omega)]
    have :=k.1.2.2.2.2.2.2;omega
  exact ⟨v,l,A,X,X,B,[X],rfl,rfl,rfl,rfl,k,k,by simp,⟨rfl,B,c,rfl,rfl⟩,by simp [fee,X]⟩

theorem debt (H : Range r t) (w : fits r t W) (s : Beach.smooth W)
    (k : Tile r t a X b i j) (g : r<X.k) :
    W a X.a-W X.a b ≤ X.a-t*r+(num X.a r-X.u) := by
  have e:=k.good.1;have f:=k.good.2.1;have y:=H.hr
  have v:=ceil_spec e (show 1≤r by omega)
  have l:=k.rule
  have x:=Int.mul_le_mul_of_nonneg_right (show r≤X.k-1 by omega)
    (show 0≤X.u by have :=k.good.2.2.1;omega)
  have z : r*X.u<X.a := by have :=k.good.2.2.2.2.2.1;omega
  have d : X.u<num X.a r := by
    by_cases o : num X.a r≤X.u
    · have :=Int.mul_le_mul_of_nonneg_right o (show 0≤r by omega)
      rw [Int.mul_comm X.u] at this;omega
    omega
  have m:=Int.mul_le_mul_of_nonneg_left (show 1≤r by omega)
    (show 0≤num X.a r by omega)
  rw [Int.mul_one] at m
  have h : num X.a r≤X.a := by
    have :=Int.mul_le_mul_of_nonneg_left (show 1≤r by omega)
      (show 0≤num X.a r-1 by omega)
    rw [Int.mul_one] at this;omega
  let B:=b+num X.a r-X.u
  have bl : width r t B := by
    have :=k.lw.1;have :=k.rw.1;have :=degree H
    unfold B width;omega
  have price:=w _ _ _ _ _ (single H k.lw ⟨e,f⟩ bl (n:=num X.a r)
      (by unfold B;omega) v.1 (by rw [Int.mul_comm];omega))
  have l2:=s X.a B X.a b
  unfold Beach.hop B at l2;unfold B at price;omega

def cover (r t h : Int) := ∀ a X b i j, Tile r t a X b i j →
   r<X.k → num X.a r-X.u≤h

theorem limitFrom (H : Range r t) (s : 0≤h)
    (w : ∀ u, 1+h≤u → (r-1)*u≤t*(3*r-1)-3 → t*(3*r-1)+u-2≤r*(u+h)) :
    cover r t h := by
  intro a X b i j k g
  have :=H.hr
  have v:=ceil_spec k.good.1 (show 1≤r by omega)
  have v1:=k.good.2.2.2.2.2.2
  have v2:=k.good.2.2.2.2.1;have v3:=k.good.2.2.1
  have e:=bounds k.lhs g
  have l : X.a≤r*(X.u+h) := by
    by_cases b0 : X.u≤h
    · have :=Int.mul_le_mul_of_nonneg_right v2 (show 0≤X.u by omega)
      have :=Int.mul_le_mul_of_nonneg_left b0 (show 0≤r by omega)
      grind
    have :=w X.u (by omega) e.1
    have :=k.rule;have :=k.lw.1;have :=k.rw.1;omega
  by_cases c : X.u+h<num X.a r
  · have p:=Int.mul_le_mul_of_nonneg_left (show X.u+h≤num X.a r-1 by omega) (show 0≤r by omega)
    rw [Int.mul_comm r (num X.a r-1)] at p;omega
  omega

theorem capNine (h : 16≤r) : cover r 9 14 := by
  refine limitFrom ⟨by omega,by decide⟩ (by decide) ?_
  intro x v b
  have :=Int.mul_le_mul_of_nonneg_left v (show 0≤r-1 by omega)
  grind

theorem capTen : cover 12 10 15 := by
  apply limitFrom ⟨by decide,by decide⟩ (by decide)
  intro x h _;omega
theorem general (H : Range r t) (g : Slim r t) : cover r t ((3*t+1)/2) := by
  have hr:=H.hr;have ht:=H.ht
  have k : t≤2*r := by
    by_cases b : 2*r<t
    · have :=Int.mul_le_mul_of_nonneg_right (show 2*r+1≤t by omega)
         (show 0≤3*r-1 by omega)
      have := Int.mul_nonneg (show 0≤r by omega) (show 0≤r by omega)
      unfold Slim at *;grind
    omega
  refine limitFrom H (by omega) ?_
  intro x v _
  generalize he : (3*t+1)/2=h at *
  have :=Int.mul_le_mul_of_nonneg_left v (show 0≤r-1 by omega)
  have :=Int.mul_le_mul_of_nonneg_left (show 3*t≤2*h by omega) (show 0≤r by omega)
  grind

end E612.Juniper
