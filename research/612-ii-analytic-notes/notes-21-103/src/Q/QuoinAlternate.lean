import QuoinClose
namespace E612.Quoin
open Large HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}

theorem full (h : Check r t A X Y) (g : Good r t Y) (a : r<X.k) (b : r<Y.k) :
    Y.u<X.u := by
  have v:=g.2.2.1;have w:=g.2.2.2.2.2.1
  have z:=h.1.2.2.2.2.2.1
  have :=Int.mul_nonneg (show 0≤X.k+Y.k-2*r-2 by omega) (show 0≤Y.u by omega)
  have f : X.a+(Y.a-(2*r-X.k)*Y.u)≤X.k*X.u := by
    have :=h.2.2;unfold Large.tax at *;omega
  grind

theorem nextLow (h : Check r t A X Y) (v : Check r t X Y B) (a : r<X.k) : Y.k≤r := by
  by_cases g : r<Y.k
  · have :=full h v.1 a g;have :=full v.rev h.1 g a;omega
  omega

inductive Alt (r : Int) : List Pt → Prop where
| one {X : Pt} : X.k≤r → Alt r [X]
| cons {X H Y : Pt} {xs : List Pt} : X.k≤r → r<H.k → Alt r (Y::xs) → Alt r (X::H::Y::xs)

theorem odd (h : Alt r xs) : ∃ k : Nat, xs.length=2*k+1 := by
  induction h with
  | one => exact ⟨0,rfl⟩
  | cons _ _ _ ih =>
    obtain ⟨k,a⟩:=ih
    exact ⟨k+1,by simp only [List.length_cons] at *;omega⟩

def divided (r t : Int) (A X : Pt) (xs : List Pt) (Z B : Pt) :=
  ∃ (l w : List Pt) (U V : Pt), xs=l++w ∧ l≠[] ∧ w≠[] ∧
    side r t U ∧ side r t V ∧ Scan r t A X l U V ∧ Scan r t U V w Z B

theorem separate (h : Scan r t A X xs Z B) (e : xs≠[]) (l : X.k≤r) (g : Z.k≤r) :
    Alt r xs ∨ divided r t A X xs Z B := by
  generalize eq : xs.length = n
  induction n using Nat.strongRecOn generalizing xs A X with
  | ind n ih =>
    cases xs with
    | nil => contradiction
    | cons h0 s =>
      rw [Scan] at h;obtain ⟨rfl,Y,a,b⟩:=h
      cases s with
      | nil => exact .inl (.one l)
      | cons h1 s =>
        rw [Scan] at b;obtain ⟨rfl,F,c,u⟩:=b
        by_cases f : Y.k≤r
        · exact .inr ⟨[X],Y::s,X,Y,rfl,by simp,by simp,⟨a.1,l⟩,⟨c.1,f⟩,
            ⟨rfl,Y,a,rfl,rfl⟩,⟨rfl,F,c,u⟩⟩
        cases s with
        | nil =>
          rw [Scan] at u;have :=u.1;subst Y;omega
        | cons h2 s =>
          have y:=u
          rw [Scan] at y;obtain ⟨rfl,Q,d,_⟩:=y
          have j:=nextLow c d (by omega)
          have v:=ih (F::s).length (by simp at eq ⊢;omega) u (by simp) j rfl
          rcases v with v|⟨u0,v0,U,V,k,k1,k2,e1,e2,g1,g2⟩
          · exact .inl (.cons l (by omega) v)
          · exact .inr ⟨X::Y::u0,v0,U,V,by simp [k],by simp,k2,e1,e2,
              ⟨rfl,Y,a,rfl,F,c,g1⟩,g2⟩
end E612.Quoin
