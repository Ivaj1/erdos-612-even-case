import CliffModes
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}

theorem scale (s : 0<k) (c : Rate (k*r) (k*b) (k*x) p q w) :
    Rate r b x p q w := by
  have e (i j : Int) : (k*i≤k*j) ↔ i≤j := by
    constructor
    · intro v
      by_cases a : j<i
      · have := Int.mul_pos s (show 0<i-j by omega)
        grind
      omega
    · intro v;exact Int.mul_le_mul_of_nonneg_left v (by omega)
  have f (i j : Int) : (k*i<k*j) ↔ i<j := by
    have :=e j i;omega
  unfold Rate Head Picks Outer at *
  simp only [show ∀ z : Int, z*(k*r)=k*(z*r) from fun z=>by grind,
    show ∀ z : Int, z*(k*b)=k*(z*b) from fun z=>by grind,
    ←Int.mul_add,←Int.mul_sub,e,f] at c
  exact c

theorem pairAdd (ha : 0≤a) (hn : 0≤n) (g : x≤y) (j : u≤v) :
    a*x+n*u≤a*y+n*v := by
  have :=Int.mul_le_mul_of_nonneg_left g ha
  have :=Int.mul_le_mul_of_nonneg_left j hn
  omega

theorem mix (v : Fit r b x y p q w) (i : Fit r b d z p q w) (ha : 0≤a) (hn : 0≤n) (hk : k=a+n)
    (hs : 1≤k) : Fit (k*r) (k*b) (a*x+n*d) (a*y+n*z) p q w := by
  obtain ⟨⟨⟨hr,hl,hh⟩,⟨xa,xb,xc,xd,xe⟩,hy⟩,hp,hw,hq,ht,h1,h2,u,v,l⟩:=v
  obtain ⟨⟨_,⟨da,db,dc,dd,de⟩,hz⟩,_,_,_,_,_,_,u',v',l'⟩:=i
  have h : Shift (k*r) (k*b) := by
    have := Int.mul_pos (show 0<k by omega) (show 0<r by omega)
    have := Int.mul_le_mul_of_nonneg_left hl (show 0≤k by omega)
    have := Int.mul_le_mul_of_nonneg_left hh (show 0≤k by omega)
    unfold Shift;grind
  subst k
  refine ⟨⟨h,⟨?_,?_,?_,?_,?_⟩,?_⟩,hp,hw,hq,ht,h1,h2,?_,?_,?_⟩
  · have :=pairAdd ha hn xa da;grind
  · have :=pairAdd ha hn xb db;grind
  · have :=pairAdd ha hn xc dc;grind
  · have :=pairAdd ha hn xd dd;grind
  · have :=pairAdd ha hn xe de;grind
  · have :=pairAdd ha hn hy hz;grind
  · have :=pairAdd ha hn u u';grind
  · have :=pairAdd ha hn v v';grind
  · intro j
    have :=pairAdd ha hn (l j).1 (l' j).1
    have :=pairAdd ha hn (l j).2 (l' j).2;grind

theorem between (v : Fit r b x y p q w) (i : Fit r b d z p q w)
    (ha : d≤j) (hn : j<x) : Rate r b j p q w := by
  have s:=mix v i (show 0≤j-d by omega) (show 0≤x-j by omega)
    (show x-d=j-d+(x-j) by omega) (by omega)
  rw [show (j-d)*x+(x-j)*d=(x-d)*j by grind] at s
  exact scale (by omega : 0<x-d) (rates s)
end E612.Cliff
