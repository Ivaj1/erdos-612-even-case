import BeachArc
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}

def hop (L x f g : Int) := max 0 (f-L) + max 0 (x-g)
def smooth (P : Cost) := ∀ L x f g, P L x-P f g≤hop L x f g
def options (r t T j L x v : Int) :=
  v=bound T j x L ∨ ∃ c a z R b, arc r t c a z R b ∧
    v=hop L x c a+b+bound T j R z

theorem low (h : Clock r t T j) (p : ¬Counter r t) (u : options r t T j L x f) :
    t-bound T j L x≤f := by
  rcases u with e|⟨u,v,w,k,b,a,e⟩
  · have :=h.pay;unfold bound at *;omega
  have :=shared h p a;unfold hop bound at *;omega

theorem ends (u : arc r t L x z R b) : width r t x ∧ width r t z := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,_,m,n,_⟩:=u
  exact ⟨⟨m.1.1,m.1.2.1⟩,n.1.1,n.1.2.1⟩
theorem wm (u : width r t L) (v : width r t x) : width r t (max L x) := by
  unfold width at *;omega

theorem joinable (h : Range r t) (u : arc r t L x z R b) (v : arc r t f g a y c) :
    ∃ k e, x≤k ∧ a≤e ∧ arc r t L k e y (b+hop z R f g+c) := by
  have z0:=wm (ends u).2 v.1
  have r0:=wm u.2.1 (ends v).1
  obtain ⟨k,xk,i⟩:=riseRight h u r0 z0 (by omega) (by omega)
  obtain ⟨e,ae,j⟩:=riseLeft h v z0 r0 (by omega) (by omega)
  have eq : b+hop z R f g+c = b+max z f-z+(c+max R g-g) := by unfold hop;omega
  exact ⟨k,e,xk,ae,by rw [eq];exact Quoin.append i j⟩

theorem applyOne (h : Range r t) (u : arc r t L x z R b) (v : options r t T j z R c) :
    ∃ g, options r t T j L x g ∧ g≤b+c := by
  rcases v with e|⟨f,l,a,y,w,s,o⟩
  · exact ⟨_,.inr ⟨_,_,_,_,_,u,rfl⟩,by unfold hop;omega⟩
  obtain ⟨k,e,m,n,p⟩:=joinable h u s
  exact ⟨_,.inr ⟨_,_,_,_,_,p,rfl⟩,by unfold hop bound at *;omega⟩

theorem applyHop (h : options r t T j f g b) :
    ∃ c, options r t T j L x c ∧ c≤hop L x f g+b := by
  rcases h with e|⟨_,_,_,_,_,s,o⟩
  · exact ⟨_,.inl rfl,by unfold hop bound at *;omega⟩
  exact ⟨_,.inr ⟨_,_,_,_,_,s,rfl⟩,by unfold hop at *;omega⟩

theorem choose (h : Clock r t T j) (p : ¬Counter r t) :
    ∃ P, correct r t T j P ∧ smooth P ∧ ∀ L x, options r t T j L x (P L x) := by
  have get (L x : Int) :
      ∃ v, options r t T j L x v ∧ ∀ a, options r t T j L x a → v≤a :=
    minInt (fun _ u=>low h p u) (show options r t T j L x (bound T j x L) from .inl rfl)
  let P (L x : Int):=Classical.choose (get L x)
  have f (L x : Int) : options r t T j L x (P L x) ∧ ∀ i, options r t T j L x i → P L x≤i :=
    Classical.choose_spec (get L x)
  refine ⟨P,⟨?_,fun L x=>⟨low h p (f L x).1,(f L x).2 _ (.inl rfl)⟩⟩,?_,fun L x=>(f L x).1⟩
  · intro L x z R b a
    obtain ⟨g,u,w⟩:=applyOne h.range a (f z R).1
    have :=(f L x).2 g u;omega
  · intro L x c a
    obtain ⟨g,u,w⟩:=applyHop (L:=L) (x:=x) (f c a).1
    have :=(f L x).2 g u;omega

theorem best (h : correct r t T j W) (m : smooth W) (u : options r t T j L x f) :
    W L x≤f := by
  rcases u with e|⟨k,v,w,l,b,a,e⟩
  · have :=(h.2 L x).2;omega
  have :=h.1 _ _ _ _ _ a
  have :=(h.2 w l).2;have :=m L x k v;omega

theorem criterion (h : Clock r t T j) :
    ¬Counter r t ↔ ∃ P, alternating r t P ∧ smooth P ∧
    ∀ L x, t-bound T j L x≤P L x ∧ P L x≤bound T j x L := by
  constructor
  · intro p;obtain ⟨P,a,b,_⟩:=choose h p;exact ⟨P,test.mp a.1,b,a.2⟩
  · rintro ⟨P,a,_⟩;exact (Quoin.criterion h.range).mpr ⟨P,a⟩
end E612.Beach
