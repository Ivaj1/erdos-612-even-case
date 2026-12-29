import PairData
namespace E612.Pairing
open E612.Large
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {t P H A B p q u v z w x y f g : Int}

theorem roundP (s : Params t P H A B p q u v z w) :
    35*(13*A-16*t-6*H)+130*(2*p-A)≤340 := by
  have l := (facts s).first
  have i := s.l
  have o := (facts s).l
  by_cases a : 2*p≤A+1
  · omega
  omega

theorem roundV (s : Params t P H A B p q u v z w) :
    260*(H+6*P+p+A+2*v-15*t) ≤ -12*t+145*H-351*(8*t-5*P)+795 ∨
    390*(H+6*P+p+A+2*v-15*t) ≤ -106*t+2050*H-78*(8*t-5*P)+1265 := by
  have z1 := roundP s
  have f := facts s
  have o := f.l;have k := f.first;have i := f.next;have j := f.b
  have h : 4*v≤8*t-H+u-B+3 ∨ 3*v≤2*B+u-H+2 := by have := s.m; omega
  rcases h with a|a
  · left; omega
  right;omega

theorem range (s : Params t P H A B p q u v z w)
    (h : 74≤t ∨ t%5=2) (e : H+6*P+p+A+2*v-15*t≥0) :
    (t=22 ∨ t=27 ∨ t=32 ∨ t=37 ∨ t=42 ∨ t=47 ∨ t=75 ∨ t=78 ∨ t=83) := by
  have i := s.top; have j := s.height
  have l := s.low
  have a := roundV s
  have f : 8*t-5*P=0 ∨ 8*t-5*P=1 ∨ 8*t-5*P=2 ∨ 8*t-5*P=3 ∨ 8*t-5*P=4 := by omega
  rcases f with b|b|b|b|b <;> omega

theorem deficit (s : Params t P H A B p q u v z w)
    (h : 74≤t ∨ t%5=2) : H+6*P+p+A+2*v-15*t<0 := by
  by_cases e : H+6*P+p+A+2*v-15*t≥0
  · have a := range s h e
    rcases s with ⟨_,b,c,d,f,g,_,i,j,_,_⟩
    subst P H A B p u v
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  omega
end E612.Pairing
