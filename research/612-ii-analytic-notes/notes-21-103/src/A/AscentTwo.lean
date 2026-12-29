import AscentLoop
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

theorem large (hr : 16≤r) (hp : 1≤p) (hq : 1≤q) (hx : 1≤x) (hy : 1≤y)
    (pair : q*x+p*y≤2*r*p*q) (big : 18*r<x+y) : 11≤p+q := by
  by_cases d : p+q≤10
  · have u : x+y≤2*r*max p q := by
      by_cases k : p≤q
      · rw [show max p q=q by omega]
        have :=Int.mul_nonneg (show 0≤q-p by omega) (show 0≤x by omega)
        apply Int.le_of_mul_le_mul_left (a:=p) _ (by omega)
        grind
      rw [show max p q=p by omega]
      have :=Int.mul_nonneg (show 0≤p-q by omega) (show 0≤y by omega)
      apply Int.le_of_mul_le_mul_left (a:=q) _ (by omega)
      grind
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤9-max p q by omega)
    grind
  omega

def cap (r x : Int) := max 0 (9*r-9-x)
theorem pairMove (s : Word r a u) (h : a i≤11*r-9) (j : a (i+3)≤11*r-9) :
    let b:=9*(u (i+1)+u (i+2)-10)
    cap r (a i)-cap r (a (i+3))≤b ∧ cap r (a (i+3))-cap r (a i)≤b ∧
    (a i≤9*r-9 → 11≤u (i+1)+u (i+2)) := by
  have t:=s.triple i;have w:=s.triple (i+1)
  have f:=Ledger.pair s i;have l:=s.hu i
  have v: 1≤u (i+2):=s.hu (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at w
  have z:=counts s.hr l v (s.ha _) (s.ha _) f (by omega)
  dsimp only [cap]
  by_cases e : 9*r-9<a i ∧ 9*r-9<a (i+3)
  · omega
  have :=large s.hr l v (s.ha _) (s.ha _) f (by omega)
  omega

def toll2 (r : Int) (a : HalfCore.Seq) (i m : Nat) :=
  phase r a i m+phase r a (i+1) m-10*m
def place (r : Int) (a : HalfCore.Seq) (i m : Nat) := cap r (a (i+3*m))
theorem reverseTravel (s : Word r a u) (g : ∀ l, l≤m → a (i+3*l)≤11*r-9) :
    (m:Int)≤toll2 r a i m ∨ place r a i 0+place r a i m≤9*toll2 r a i m := by
  suffices place r a i 0-place r a i m≤9*toll2 r a i m ∧
      ((m:Int)≤toll2 r a i m ∨ place r a i 0+place r a i m≤9*toll2 r a i m) from this.2
  induction m with
  | zero => simp [toll2,phase,total]
  | succ m ih =>
    obtain ⟨l,h⟩:=ih (fun l h=>g l (by omega))
    have v:=g (m+1) (by omega)
    rw [show i+3*(m+1)=i+3*m+3 by omega] at v
    have e:=pairMove s (g m (by omega)) v
    dsimp only at e
    rw [show i+3*m+3=i+3*(m+1) by omega] at e
    have b : toll2 r a i (m+1)=toll2 r a i m+(u (i+3*m+1)+u (i+3*m+2)-10) := by
      unfold toll2;rw [grow s,grow s,show i+1+3*m+1=i+3*m+2 by omega];omega
    unfold place cap at *;omega
end E612.Ascent
