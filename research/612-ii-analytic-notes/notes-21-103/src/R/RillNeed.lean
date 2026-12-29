import RillBend
namespace E612.Rill
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Ness


def loss (θ p q w : Int) := max 0 (-(1000*θ*(p+q+w-27)/(2*q-p-w)))
def lead (θ p q w : Int) := -(1000*(θ*(p+q+w-27)-2*(q-w)+13*(q-p))/(2*q-p-w))
def want (A B θ p q w : Int) : List Claim :=
  if (q==11 && p+q+w<29) || (q≤13 && p+q+w<28) then [] else
    let l:=loss θ p q w
    let f:=lead θ p q w
    if l==0 && f≤-(raster B) then [] else
      let z:=hull A B p q w
      if z.low≤z.high then [⟨z.span,l,f⟩] else []

theorem request (θ : Int) (z : 0<2*q-p-w) :
    Pay θ (-lead θ p q w) (loss θ p q w) p q w := by
  have :=divLower (1000*θ*(p+q+w-27)) z
  have :=divLower (1000*(θ*(p+q+w-27)-2*(q-w)+13*(q-p))) z
  have :=Int.mul_le_mul_of_nonneg_right
    (show -(1000*θ*(p+q+w-27)/(2*q-p-w))≤loss θ p q w by unfold loss;omega)
    (show 0≤2*q-p-w by omega)
  unfold Pay lead
  grind

theorem wantOk (θ : Int) (m : Gap r b A B u v n) (h : 0<k)
    (e : Fit (k*r) (k*b) (k*j) y p q w) :
    Pay θ (raster B) 0 p q w ∨
    ∃ t∈want A B θ p q w, t.src.covers u v n j ∧ Pay θ (-t.lead) t.loss p q w := by
  have z : 0<2*q-p-w :=by have :=e.hq;have :=e.top;omega
  have t:=request θ z
  have a:=hullOk m h e
  have f:=feasible m.toMix a
  simp only [want,ite_eq_left f]
  split
  next v0 => simp at v0;have :=e.first;have :=e.second;omega
  split
  next v0 => simp at v0;exact Or.inl (payUp (by omega) t (by omega) (by omega))
  exact Or.inr ⟨_,List.mem_cons_self ..,a.1,t⟩

def row (l h : Int) := (List.range (h+1-l).toNat).map (fun (i : Nat)=>l+(i:Int))
theorem rowOK (a : l≤i) (b : i≤h) : i∈row l h := by
  simp only [row,List.mem_map,List.mem_range]
  exact ⟨(i-l).toNat,by omega,by omega⟩

def sky (A B θ : Int) :=
  corner A B ++ (row 1 18).flatMap (fun p=>
    (row 1 (19-p)).flatMap (fun w=>
      (row 11 (30-p-w)).flatMap (fun q=>want A B θ p q w)))

theorem demand (θ : Int) (m : Gap r b A B u v n) : Proper r b θ u v n B (sky A B θ) := by
  constructor
  · intro j i f g a
    obtain ⟨t,v0,p⟩:=farOk m i f g a
    exact ⟨t,List.mem_append_left _ v0,p⟩
  constructor
  · intro j i f a
    obtain ⟨t,v0,p⟩:=cornerOk m i f a
    exact ⟨t,List.mem_append_left _ v0,p⟩
  intro k j y p q w h e
  rcases wantOk θ m h e with a|⟨t,v0,z⟩
  · exact Or.inl a
  have :=e.hp;have :=e.hw;have :=e.hq;have :=e.top
  refine Or.inr ⟨t,?_,z⟩
  simp only [sky,List.mem_append,List.mem_flatMap]
  exact Or.inr ⟨p,rowOK (by omega) (by omega),w,rowOK (by omega) (by omega),
    q,rowOK (by omega) (by omega),v0⟩

end E612.Rill
