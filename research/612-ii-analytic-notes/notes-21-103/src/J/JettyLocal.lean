import JettyPrefix
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

theorem part (s : Trail r n a b t) (k : i≤n) :
    ∃ N, Road r upper (a i) (b i) (a n) (b n) (mass a b t n-mass a b t i) N := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le k
  rw [slideMass]
  have h : ∀ x y : Int, x+y-x=y := by intros;omega
  rw [h]
  exact pack (slideTrail s)

theorem bestPart (w : Core r n a b t) (lo : i≤j) (hi : j≤n)
    (s : Road r upper (a i) (b i) (a j) (b j) I J) :
    mass a b t j-mass a b t i≤I := by
  obtain ⟨K,u⟩:=pack (trim w.line (show i≤n by omega))
  obtain ⟨F,v⟩:=part w.line hi
  have :=replace w.best (Bank.chain u (Bank.chain s v))
  omega

def centers (t : Series) (i j : Nat) :=
   HalfCore.total t 0 j-HalfCore.total t 0 i-9*((j:Int)-i)
def reduced (a b t : Series) (i j : Nat) :=
   min (centers t i j) (min (centers t i j+b i-b j) (centers t i j+a j-a i))

theorem jump (w : Core r n a b t) (lo : i≤j) (hi : j≤n)
    (s : pivot r q (a i) (b i) (a j) (b j)) :
    centers t i j+9≤q := by
  have h1:= (w.line.on i (by omega)).2.1
  have h2:= (w.line.on j hi).2.1
  have v:=bestPart w lo hi (.move h1 s (.stop h2))
  unfold mass at v;unfold centers;omega

theorem lowStep (w : Core r n a b t) (h : i<n)
    (s : pivot r q (a i) (b i) (a (i+1)) (b (i+1))) : t i≤q := by
  have this : centers t i (i+1)+9≤q := jump w (by omega) h s
  unfold centers at this
  rw [HalfCore.join] at this
  simp only [HalfCore.total,Nat.zero_add] at this;omega

theorem showCosts (a b t : Series) (i j : Nat) :
    mass a b t j-mass a b t i =
      centers t i j+(centers t i j+b i-b j)+(centers t i j+a j-a i) := by
  unfold mass centers;omega
end E612.Jetty
