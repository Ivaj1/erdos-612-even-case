import LargeCounter
import YewPair
namespace E612.Yew
open E612.Large
set_option maxHeartbeats 8500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q R S T a b c d A X Y U V W B p q u v z w : Int}

variable {h f g i j m l z₀ : Int}
structure Long (t h f g i j P Q R S A B X Y U V a b u v z w : Int) : Prop where
  left : usable t A (A+h-b-2*a) 2
  big : usable t (11*t-b-2*a) (A+b-2*a) 6
  little : usable t (2*b) b 2
  narrow : usable t (2*a) a 2
  center : usable t (11*t-2*b-a) (3*a-2*b) 6
  e0 : usable t h 1 2
  e1 : usable t f 1 3
  e2 : usable t g 1 3
  e3 : usable t i 1 3
  e4 : usable t j 1 2
  s0 : Span t A h 1 P f 1 X 6
  s1 : Span t X f 1 Q g 1 Y 5
  s2 : Span t Y g 1 R i 1 U 4
  s3 : Span t U i 1 S j 1 V 3
  side : V=11*t+1-j-B
  low : usable t B u 2
  high : usable t (11*t+u-j-B) v 6
  last : usable t z w 2
  pb : z=j+v-u
  pc : w=v+z-B
  balance : t+10-2*B+2*v-a<0

theorem chain (r : Long t h f g i j P Q R S A B X Y U V a b u v z w) :
    Counter 4 t := by
  have ha:=getRank r.left;have hh:=getRank r.big
  have hf:=getRank r.little;have hc:=getRank r.narrow;have hj:=getRank r.center
  have hb:=getRank r.low;have hv:=getRank r.high;have hz:=getRank r.last
  have :=r.pb;have :=r.pc;have :=r.side
  have h0:=getRank r.e0
  have h1:=getRank r.e1
  have h2:=getRank r.e2
  have h3:=getRank r.e3
  have h4:=getRank r.e4
  have e0:=r.s0.width
  obtain ⟨s0,t0⟩:=pairSpan r.s0 h0 h1 (by decide) (by decide)
  have e1:=r.s1.width
  obtain ⟨s1,t1⟩:=pairSpan r.s1 h1 h2 (by decide) (by decide)
  have e2:=r.s2.width
  obtain ⟨s2,t2⟩:=pairSpan r.s2 h2 h3 (by decide) (by decide)
  have e3:=r.s3.width
  obtain ⟨s3,t3⟩:=pairSpan r.s3 h3 h4 (by decide) (by decide)
  have top:=clean hc hj hc (by decide) (by decide) (by simp only [cell];omega)
  have m0:=clean hf hc hj (by decide) (by decide) (by simp only [cell];omega)
  have m1:=clean hh hf hc (by decide) (by decide) (by simp only [cell];omega)
  have m2:=clean ha hh hf (by decide) (by decide) (by simp only [cell];omega)
  have m3:=clean h0 ha hh (by decide) (by decide) (by simp only [cell];omega)
  have l0:=clean ha h0 (getRank r.s0.first) (by decide) (by decide) (by simp only [cell];omega)
  have l1:=clean (getRank r.s0.second) h1 (getRank r.s1.first) (by decide) (by decide) (by simp only [cell];omega)
  have l2:=clean (getRank r.s1.second) h2 (getRank r.s2.first) (by decide) (by decide) (by simp only [cell];omega)
  have l3:=clean (getRank r.s2.second) h3 (getRank r.s3.first) (by decide) (by decide) (by simp only [cell];omega)
  have l4:=clean (getRank r.s3.second) h4 hb (by decide) (by decide) (by simp only [cell];omega)
  have b1:=clean h4 hb hv (by decide) (by decide) (by simp only [cell];omega)
  have b2:=clean hb hv hz (by decide) (by decide) (by simp only [cell];omega)
  have b3:=clean hv hz hz (by decide) (by decide) (by simp only [cell];omega)
  have j0 := Segment.one top
  have j1:=j0.join (.one m0.rev)
  have j2:=j1.join (.one m1.rev)
  have j3:=j2.join (.one m2.rev)
  have j4:=j3.join (.one m3.rev)
  have j5:=j4.join (.one l0)
  have j6:=j5.join (.one s0)
  have j7:=j6.join (.one t0)
  have j8:=j7.join (.one l1)
  have j9:=j8.join (.one s1)
  have j10:=j9.join (.one t1)
  have j11:=j10.join (.one l2)
  have j12:=j11.join (.one s2)
  have j13:=j12.join (.one t2)
  have j14:=j13.join (.one l3)
  have j15:=j14.join (.one s3)
  have j16:=j15.join (.one t3)
  have j17:=j16.join (.one l4)
  have j18:=j17.join (.one b1)
  have j19:=j18.join (.one b2)
  have j20:=j19.join (.one b3)
  have j21:=j20.join (.one b3.rev)
  have j22:=j21.join (.one b2.rev)
  have j23:=j22.join (.one b1.rev)
  have j24:=j23.join (.one l4.rev)
  have j25:=j24.join (.one t3.rev)
  have j26:=j25.join (.one s3.rev)
  have j27:=j26.join (.one l3.rev)
  have j28:=j27.join (.one t2.rev)
  have j29:=j28.join (.one s2.rev)
  have j30:=j29.join (.one l2.rev)
  have j31:=j30.join (.one t1.rev)
  have j32:=j31.join (.one s1.rev)
  have j33:=j32.join (.one l1.rev)
  have j34:=j33.join (.one t0.rev)
  have j35:=j34.join (.one s0.rev)
  have j36:=j35.join (.one l0.rev)
  have j37:=j36.join (.one m3)
  have j38:=j37.join (.one m2)
  have j39:=j38.join (.one m1)
  have j40:=j39.join (.one m0)
  apply Failure.counter
  apply j40.closed
  have :=r.balance
  simp only [cell]
  omega

end E612.Yew
