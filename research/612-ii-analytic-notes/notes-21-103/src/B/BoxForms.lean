import HalfCore
namespace E612.Boxes
open HalfCore
set_option maxHeartbeats 3800000
set_option linter.unusedVariables false
variable {r d x y z p q w k m t l j u v a b c : Int} {n : Nat}


structure Forms (r x y z p q w m : Int) : Prop where
  pos : 1≤m
  cap : m≤2*r
  base : y≤m*q
  left : y+x≤m*q+(2*r-m)*p
  right : y+z≤m*q+(2*r-m)*w
  both : y+x+z≤m*q+(2*r-m)*(p+w)

theorem expand (hy : 0<y) (hq : 0<q) (e : Contact r x y z p q w k) :
    Forms r x y z p q w k := by
  rcases e with ⟨a,b,c,d⟩
  have h : 1≤k := by
    by_cases j : k≤0
    · have := Int.mul_nonneg (show 0≤-k by omega) (show 0≤q by omega)
      rw [Int.neg_mul] at this;omega
    omega
  refine ⟨h,c,b,by omega,by omega,?_⟩
  rw [Int.mul_add];omega

theorem ceil (hq : 0<q) (y : Int) : (((y-1)/q+1)-1)*q<y ∧ y≤((y-1)/q+1)*q := by
  have := Int.emod_add_ediv_mul (y-1) q
  have := Int.emod_lt_of_pos (y-1) hq
  have := Int.emod_nonneg (y-1) (show q≠0 by omega)
  rw [Int.add_sub_cancel,Int.add_mul,Int.one_mul];omega

theorem project (hq : 0<q) (f : y≤k*q) (h : k≤m)
    (e : y+x≤m*q+(2*r-m)*p) (g : x*q+y*p≤2*r*p*q) :
    y+x≤k*q+(2*r-k)*p := by
  by_cases b : q≤p
  · have := Int.mul_nonneg (show 0≤m-k by omega) (show 0≤p-q by omega)
    grind
  have := Int.mul_nonneg (show 0≤k*q-y by omega) (show 0≤q-p by omega)
  apply Int.le_of_mul_le_mul_right (a:=q) _ hq
  grind

theorem tighten (hq : 0<q) (e : Forms r x y z p q w m)
    (g : x*q+y*p≤2*r*p*q) (j : z*q+y*w≤2*r*w*q) :
    Contact r x y z p q w ((y-1)/q+1) := by
  let k := (y-1)/q+1
  obtain ⟨e0,e1⟩ := ceil hq y
  have hk : k≤m := by
    have h := Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le e0 e.base) (show 0≤q by omega)
    unfold k; omega
  have l := project hq e1 hk e.left g
  have u := project hq e1 hk e.right j
  have i : (x+z)*q+y*(p+w)≤2*r*(p+w)*q := by grind
  have b := project hq e1 hk (show y+(x+z)≤m*q+(2*r-m)*(p+w) by have := e.both;omega) i
  rw [Int.mul_add] at b
  refine ⟨e0,e1,Int.le_trans hk e.cap,?_⟩
  omega

def Relax (r : Int) (f g : HalfCore.Seq) : Prop :=
  ∀ i, ∃ m, Forms r (f i) (f (i+1)) (f (i+2)) (g i) (g (i+1)) (g (i+2)) m

variable {f g : HalfCore.Seq}

theorem adjacent (s : Relax r f g) (hn : 0<n) (pf : per n f) (pg : per n g)
    (hg : ∀ i, 0<g i) (i : Nat) :
    f i*g (i+1)+f (i+1)*g i≤2*r*g i*g (i+1) := by
  obtain ⟨m,a⟩ := s (i+n-1)
  rw [show i+n-1+1=i+n by omega,show i+n-1+2=i+1+n by omega,pf i,pg i,pf (i+1),pg (i+1)] at a
  obtain ⟨l,b⟩ := s i
  by_cases e : g i≤g (i+1)
  · exact pairSmall (hg i) e a.base (by have := a.right;omega)
  have := pairSmall (r:=r) (y:=f i) (hg (i+1)) (show g (i+1)≤g i by omega) b.base
    (by have := b.left;omega)
  grind

theorem exactRelax (hn : 0<n) (pf : per n f) (pg : per n g)
    (hf : ∀ i, 0<f i) (hg : ∀ i, 0<g i) : Checks r f g ↔ Relax r f g := by
  constructor
  · intro h i
    obtain ⟨m,e⟩ := h i
    exact ⟨m,expand (hf _) (hg _) e⟩
  intro s i
  obtain ⟨m,e⟩ := s i
  have z := adjacent s hn pf pg hg (i+1)
  refine ⟨_,tighten (hg _) e (adjacent s hn pf pg hg i) ?_⟩
  simp only [Nat.add_assoc,Nat.reduceAdd] at z
  grind
end E612.Boxes
