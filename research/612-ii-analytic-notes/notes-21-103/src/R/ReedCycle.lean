import ReedPair
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

variable {T X Y U : Int}

structure Plan (t a b c e h g j k P Q T A B X Y U p q u v z w : Int) : Prop where
  start : usable t A p 2
  high : usable t (8*t+p-a-A) q 5
  l0 : usable t a h 1
  l1 : usable t b g 2
  l2 : usable t c j 3
  l3 : usable t e k 2
  s0 : Span t A a h P b g X 5
  s1 : Span t X b g Q c j Y 4
  s2 : Span t Y c j T e k U 3
  side : U=8*t+k-e-B
  sideB : usable t B u 2
  sideV : usable t (8*t+u-e-B) v 4
  sideZ : usable t z w 2
  taxA : 8*t+3*a≤5*p+4*A
  cheap : a≤p
  pa : q=p+A-a
  pb : z=e+v-u
  pc : w=v+z-B
  balance : t-A-2*B+p+2*v-a+2*(h+g+j+k)<0

theorem cycle (r : Plan t a b c e h g j k P Q T A B X Y U p q u v z w) : Counter 3 t := by
  have ha:=getRank r.start;have hh:=getRank r.high
  have hb:=getRank r.sideB;have hv:=getRank r.sideV;have hz:=getRank r.sideZ
  have f:=getRank r.l0;have l:=getRank r.l1
  have d:=getRank r.l2;have o:=getRank r.l3
  have e0:=r.s0.width;have e1:=r.s1.width;have e2:=r.s2.width
  have e3:=r.side;have :=r.pa;have :=r.pb;have :=r.pc
  have :=r.taxA;have :=r.cheap
  obtain ⟨mid,top⟩:=Delta.shared f ha hh (by simp only [cell];omega)
    (by simp only [cell];omega) (by simp only [cell];omega) (by simp only [cell];omega)
  obtain ⟨s1,t1⟩:=pairSpan r.s0 f l (by decide) (by decide)
  obtain ⟨s2,t2⟩:=pairSpan r.s1 l d (by decide) (by decide)
  obtain ⟨s3,t3⟩:=pairSpan r.s2 d o (by decide) (by decide)
  have l0:=clean ha f (getRank r.s0.first) (by decide) (by decide) (by simp only [cell];omega)
  have l1:=clean (getRank r.s0.second) l (getRank r.s1.first) (by decide) (by decide) (by simp only [cell];omega)
  have l2:=clean (getRank r.s1.second) d (getRank r.s2.first) (by decide) (by decide) (by simp only [cell];omega)
  have l3:=clean (getRank r.s2.second) o hb (by decide) (by decide) (by simp only [cell];omega)
  have b1:=clean o hb hv (by decide) (by decide) (by simp only [cell];omega)
  have b2:=clean hb hv hz (by decide) (by decide) (by simp only [cell];omega)
  have b3:=clean hv hz hz (by decide) (by decide) (by simp only [cell];omega)
  have r0 := Segment.one top
  have r1 := r0.join (.one mid.rev)
  have r2 := r1.join (.one l0)
  have r3 := r2.join (.one s1)
  have r4 := r3.join (.one t1)
  have r5 := r4.join (.one l1)
  have r6 := r5.join (.one s2)
  have r7 := r6.join (.one t2)
  have r8 := r7.join (.one l2)
  have r9 := r8.join (.one s3)
  have r10 := r9.join (.one t3)
  have r11 := r10.join (.one l3)
  have r12 := r11.join (.one b1)
  have r13 := r12.join (.one b2)
  have r14 := r13.join (.one b3)
  have r15 := r14.join (.one b3.rev)
  have r16 := r15.join (.one b2.rev)
  have r17 := r16.join (.one b1.rev)
  have r18 := r17.join (.one l3.rev)
  have r19 := r18.join (.one t3.rev)
  have r20 := r19.join (.one s3.rev)
  have r21 := r20.join (.one l2.rev)
  have r22 := r21.join (.one t2.rev)
  have r23 := r22.join (.one s2.rev)
  have r24 := r23.join (.one l1.rev)
  have r25 := r24.join (.one t1.rev)
  have r26 := r25.join (.one s1.rev)
  have r27 := r26.join (.one l0.rev)
  have r28 := r27.join (.one mid)
  apply Failure.counter
  apply r28.closed
  have :=r.balance
  simp only [cell]
  omega

end E612.Reed
