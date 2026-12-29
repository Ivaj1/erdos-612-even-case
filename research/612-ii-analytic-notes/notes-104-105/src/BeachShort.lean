import BeachSingle
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}

def cross (r t L x z R : Int) := min (hop L x z R) (jump r t L x z R)
def boundPair (r t : Int) (P : Cost) :=
  ∀ L x z R, width r t L → width r t x → width r t z → width r t R →
    P L x-P z R≤cross r t L x z R
def due (r t : Int) (P : Cost) (A X : Pt) (s : List Pt) (Z B : Pt) :=
  P A.a X.a-P Z.a B.a≤fee r t s

def openArc (r t : Int) (A X : Pt) (s : List Pt) (Z B : Pt) :=
  width r t A.a ∧ width r t B.a ∧ side r t X ∧ side r t Z ∧ s≠[] ∧ Scan r t A X s Z B

def detour (r t : Int) (A X : Pt) (s : List Pt) (Z B : Pt) :=
  ∃ (l w : List Pt) (H J K M C D E F : Pt),
   A.a=C.a ∧ X.a=D.a ∧ Z.a=E.a ∧ B.a=F.a ∧
   openArc r t C D l H J ∧ openArc r t K M w E F ∧
   l.length<s.length ∧ w.length<s.length ∧
   fee r t l+cross r t H.a J.a K.a M.a+fee r t w≤fee r t s

def slim (r t : Int) (A X : Pt) (s : List Pt) (Z B : Pt) :=
  openArc r t A X s Z B ∧ Alt r s ∧ fee r t s<cross r t A.a X.a Z.a B.a ∧
  ¬detour r t A X s Z B

def cover (r t : Int) (P : Cost) :=
  ∀ A X s Z B, slim r t A X s Z B → due r t P A X s Z B

theorem promote (v : boundPair r t W) (p : cover r t W)
    (h : openArc r t A X xs Z B) : due r t W A X xs Z B := by
  generalize e : xs.length=n
  induction n using Nat.strongRecOn generalizing A X xs Z B with
  | ind n ih =>
    have ⟨l,m,x,z,k,s⟩:=h
    have wx : width r t X.a:=⟨x.1.1,x.1.2.1⟩
    have wz : width r t Z.a:=⟨z.1.1,z.1.2.1⟩
    by_cases big : cross r t A.a X.a Z.a B.a≤fee r t xs
    · have :=v _ _ _ _ l wx wz m;unfold due;omega
    by_cases d : detour r t A X xs Z B
    · obtain ⟨a,c,H,J,K,M,C,D,E,F,h1,h2,h3,h4,fa,fc,g,j,f⟩:=d
      have u:=ih a.length (by omega) fa rfl;have w:=ih c.length (by omega) fc rfl
      have q:=fa.2.2.2.1.1;have t0:=fc.2.2.1.1
      have :=v H.a J.a K.a M.a ⟨q.1,q.2.1⟩ fa.2.1 fc.1 ⟨t0.1,t0.2.1⟩
      unfold due at *;rw [h1,h2,h3,h4];omega
    rcases separate s k x.2 z.2 with a|⟨a,c,U,V,u,v0,w,i,j,g,f⟩
    · exact p _ _ _ _ _ ⟨h,a,by omega,d⟩
    have a0:=List.length_pos_iff.mpr v0;have a1:=List.length_pos_iff.mpr w
    subst xs;rw [List.length_append] at e
    have q:=ih a.length (by omega) (show openArc r t A X a U V from
      ⟨l,⟨j.1.1,j.1.2.1⟩,x,i,v0,g⟩) rfl
    have r0:=ih c.length (by omega) (show openArc r t U V c Z B from
      ⟨⟨i.1.1,i.1.2.1⟩,m,j,z,w,f⟩) rfl
    unfold due at *;rw [cat];omega

theorem normal (h : Clock r t T j) :
    ¬Counter r t ↔ ∃ P, correct r t T j P ∧ boundPair r t P ∧ smooth P ∧ cover r t P := by
  constructor
  · intro p
    obtain ⟨P,u,w,m⟩:=choose h p
    refine ⟨P,u,fun _ _ _ _ a b c d=>sharp h.range w u.1 a d b c,w,?_⟩
    intro A X s Z B sa
    obtain ⟨⟨l,f,x,z,k,g⟩,u0,_⟩:=sa
    exact test.mp u.1 A X Z B s l f x z k g u0
  · rintro ⟨P,u,_⟩;exact (classify h).mpr ⟨P,u⟩

theorem short (h : Range r t) :
    ¬Counter r t ↔ ∃ P, boundPair r t P ∧ cover r t P := by
  constructor
  · intro p
    obtain ⟨P,_,w,_,k⟩:=(normal (canonical h (j:=0) (by decide) (by have :=degree h;omega))).mp p
    exact ⟨P,w,k⟩
  · rintro ⟨P,w,k⟩
    apply (Quoin.criterion h).mpr
    exact ⟨P,fun A X Z B s l f x z g a _=>promote w k ⟨l,f,x,z,g,a⟩⟩

theorem noSingle (q : slim r t A X [X] Z B) (h : Range r t) : False := by
  obtain ⟨⟨l,g,x,z,_,u⟩,_,v,_⟩:=q
  rw [Scan] at u;obtain ⟨_,K,i,f⟩:=u;rw [Scan] at f;obtain ⟨rfl,rfl⟩:=f
  have e : ceil r X.a≤X.u := by
    have :=h.hr
    have :=(ceil_spec x.1.1 (show 1≤r by omega)).2.1
    have :=Int.mul_le_mul_of_nonneg_right x.2 (show 0≤X.u by have :=x.1.2.2.1;omega)
    have :=x.1.2.2.2.2.2
    by_cases w : X.u<num X.a r
    · have :=Int.mul_le_mul_of_nonneg_right (show X.u≤num X.a r-1 by omega) (show 0≤r by omega)
      grind
    unfold ceil;omega
  have a:=i.2.1
  have j : (2*r-1)*t=t*(3*r-1)-t*r:=by grind
  simp only [fee,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,Int.natCast_zero,Int.natCast_one,Int.natCast_add,
    cross,jump,show max X.a X.a=X.a by omega,Int.mul_one,Int.zero_add,Int.add_zero] at v
  rw [Int.mul_comm r t] at v;omega

theorem requires (h : Range r t) (q : slim r t A X xs Z B) :
    ∃ k : Nat, 1≤k ∧ xs.length=2*k+1 := by
  have ⟨a,alt,_⟩:=q
  obtain ⟨k,b⟩:=odd alt
  by_cases c : 1≤k
  · exact ⟨k,c,b⟩
  have g : xs=[X] := by
    have s:=a.2.2.2.2.2
    cases xs with
    | nil => simp at b
    | cons y ys =>
      simp only [List.length_cons] at b
      have : ys=[] :=List.length_eq_zero_iff.mp (by omega)
      subst ys;rw [Scan] at s;rw [s.1]
  subst xs;exact False.elim (noSingle q h)
end E612.Beach
