import BeachPrice
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}

def ceil (r x : Int) := num x r
def jump (r t L x z R : Int) :=
  max (max x z-r*t) ((2*r-1)*t+ceil r (max x z)-L-R)

theorem ceilMono (h : Range r t) (u : 1≤x) (v : x≤z) :
    ceil r x≤ceil r z ∧ ceil r z≤ceil r x+(z-x) := by
  have hr:=h.hr
  have p:=ceil_spec u (show 1≤r by omega)
  have q:=ceil_spec (show 1≤z by omega) (show 1≤r by omega)
  have a : num x r≤num z r :=by
    by_cases e : num z r<num x r
    · have :=Int.mul_le_mul_of_nonneg_right (show num z r≤num x r-1 by omega)
         (show 0≤r by omega);omega
    omega
  unfold ceil
  refine ⟨a,?_⟩
  by_cases e : num x r+(z-x)<num z r
  · have :=Int.mul_le_mul_of_nonneg_right (show num x r+(z-x)≤num z r-1 by omega)
       (show 0≤r by omega)
    have :=Int.mul_nonneg (show 0≤z-x by omega) (show 0≤r-1 by omega)
    grind
  omega

theorem cap (h : Range r t) (u : 1≤x) : 1≤ceil r x ∧ ceil r x≤x ∧ x≤r*ceil r x := by
  have hr:=h.hr
  have p:=ceil_spec u (show 1≤r by omega)
  have a := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤num x r-1 by omega)
  unfold ceil
  grind

theorem seatOne (h : Range r t) (s : width r t x) (u : width r t L)
    (v : width r t R) (m : t*(3*r-1)+ceil r x≤L+x+R) :
    arc r t L x x R (x-r*t) := by
  let p:=L+x+R-t*(3*r-1)
  have b:=cap h s.1
  have a : ceil r x≤p := by unfold p;omega
  have e:=ceil_spec s.1 (show 1≤p by omega)
  have hr:=h.hr
  have l : num x p≤r :=by
    by_cases w : r<num x p
    · have :=Int.mul_le_mul_of_nonneg_left a (show 0≤r by omega)
      have :=Int.mul_le_mul_of_nonneg_right (show r≤num x p-1 by omega) (show 0≤p by omega)
      omega
    omega
  have f:=one h u (show L≤L by omega)
  have g:=one h v (show R≤R by omega)
  have i:=basic s.1 (show 1≤p by omega) s.2 (show num x p≤2*r by omega)
  have k:=exactEdge i f.1 g.1 (by have :=f.2;simp only;omega) (by have :=g.2;simp only;omega)
    (by simp only [fill,p];omega)
  exact ⟨u,v,_,_,_,_,[_],rfl,rfl,rfl,rfl,⟨i,l⟩,⟨i,l⟩,by simp,
    ⟨rfl,_,k,rfl,rfl⟩,by simp [fee];grind⟩

theorem minSingle (h : Range r t) (u : 1≤x) (v : 1≤z) (w : 1≤a)
    (s : t*(3*r-1)+ceil r a≤f+a+g) :
    jump r t L x z R≤hop L x f a+(a-r*t)+hop a g z R := by
  let b:=max x z
  have m : ceil r b≤ceil r a+max 0 (b-a) := by
    by_cases l : b≤a
    · have :=(ceilMono h (show 1≤b by unfold b;omega) l).1;omega
    have :=(ceilMono h w (show a≤b by omega)).2;omega
  have e : (2*r-1)*t=t*(3*r-1)-r*t := by grind
  unfold jump hop;unfold b at m;omega

theorem atMost (h : Range r t) (m : smooth W) (u : width r t L) (v : width r t R)
    (s : width r t x) (k : width r t z)
    (base : ∀ a f g, width r t a → width r t f → width r t g →
      t*(3*r-1)+ceil r a≤f+a+g → W f a-W a g≤a-r*t) :
    W L x-W z R≤jump r t L x z R := by
  let a:=max x z
  have aa : width r t a:=wm s k
  let f:=max L (t*(3*r-1)+ceil r a-a-R)
  have q:=cap h aa.1
  have l:=u.1;have w:=v.1
  have ff : width r t f:=by have :=u.2;unfold f width;omega
  have n:=base a f R aa ff v (by unfold f;omega)
  have :=m L x f a;have :=m a R z R
  have e : (2*r-1)*t=t*(3*r-1)-r*t := by grind
  unfold hop f a at *;unfold jump;omega

theorem sharp (h : Range r t) (m : smooth W) (b : fits r t W)
    (u : width r t L) (v : width r t R) (s : width r t x) (k : width r t z) :
    W L x-W z R≤min (hop L x z R) (jump r t L x z R) := by
  have p:=atMost h m u v s k (fun _ _ _ a l e c=>b _ _ _ _ _ (seatOne h a l e c))
  have :=m L x z R;omega
end E612.Beach
