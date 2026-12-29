import Std
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}

def Shift (r b : Int) := 1≤r ∧ -2*r≤b ∧ b≤r

def Floor (r b x h : Int) :=
  0≤x ∧ x≤8500*r ∧ 50000*r*25-114*x≤25*(h+1000*b) ∧
  1184000*r-70*x≤27*(h+1000*b) ∧ 27000*r≤h+1000*b

structure Cut (r b x y : Int) : Prop where
  phase : Shift r b
  low : Floor r b x (2*x+15*y)
  pos : 0≤y

structure Fit (r b x y p q w : Int) extends Cut r b x y : Prop where
  hp : 1≤p
  hw : 1≤w
  hq : 11≤q
  top : p+q+w≤30
  first : q=11 → 29≤p+q+w
  second : q≤13 → 28≤p+q+w
  left : q*(x+y)≤p*(x+2*y+1000*r*(2*q-27))+100*r
  right : q*y≤w*(x+2*y+1000*r*(2*q-27))+100*r
  tight : p+q+w≤27 →
    q*(x+y)≤p*(x+2*y+1000*r*(2*q-27))+2*r ∧
    q*y≤w*(x+2*y+1000*r*(2*q-27))+2*r

theorem floorSum (c : Cut r b x y) : 19600*r≤3*(x+2*y) := by
  obtain ⟨⟨_,_,_⟩,s,_⟩:=c
  unfold Floor at s
  omega

theorem defects (c : Fit r b x y p q w) (a : p+q+w≤26) :
    p+q+w=26 ∧ 15≤q ∧ q≤18 := by
  have :=c.hp;have :=c.hw;have :=c.hq;have :=c.second
  have h : 14≤q ∧ q≤24 := by omega
  have hr:=c.phase.1
  obtain ⟨left,right⟩:=c.tight (by omega)
  have f:=floorSum c.toCut
  have m := Int.mul_nonneg (show 0≤q-p-w by omega) (show 0≤3*(x+2*y)-19600*r by omega)
  have h1:= Int.mul_nonneg (show 0≤26-q-p-w by omega)
    (show 0≤19600+3000*(2*q-27) by omega)
  have e : 19600*(2*q-26)≤3000*(26-q)*(2*q-27)+12 := by
    by_cases o : 19600*(2*q-26)≤3000*(26-q)*(2*q-27)+12
    · exact o
    have := Int.mul_pos (show 0<19600*(2*q-26)-(3000*(26-q)*(2*q-27)+12) by omega)
      (show 0<r by omega)
    have := Int.mul_nonneg h1 (show 0≤r by omega)
    grind
  have v : 15≤q ∧ q≤18 := by
    by_cases t : q≤14
    · have : q=14 :=by omega
      subst q;omega
    by_cases t : 19≤q
    · have :=Int.mul_nonneg (show 0≤q-19 by omega) (show 0≤q-19 by omega)
      grind
    omega
  by_cases t : p+q+w=26
  · exact ⟨t,v⟩
  have h2:= Int.mul_nonneg (show 0≤25-q-p-w by omega)
    (show 0≤19600+3000*(2*q-27) by omega)
  have e1 : 19600*(2*q-25)≤3000*(25-q)*(2*q-27)+12 := by
    by_cases o : 19600*(2*q-25)≤3000*(25-q)*(2*q-27)+12
    · exact o
    have aux := Int.mul_pos (show 0<19600*(2*q-25)-(3000*(25-q)*(2*q-27)+12) by omega)
      (show 0<r by omega)
    have := Int.mul_nonneg h2 (show 0≤r by omega)
    grind
  have := Int.mul_nonneg (show 0≤(q-16)*(q-16) by
    by_cases d : 16≤q
    · exact Int.mul_nonneg (by omega) (by omega)
    have := Int.mul_nonneg (show 0≤16-q by omega) (show 0≤16-q by omega)
    grind) (show (0:Int)≤1 by decide)
  grind
end E612.Cliff
