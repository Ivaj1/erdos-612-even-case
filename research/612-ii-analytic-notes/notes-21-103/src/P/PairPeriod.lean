import PairRank
import LargeCounter
namespace E612.Pairing
open E612.Large
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
variable {t P H A B p q u v z w x y f g : Int}

theorem period (s : Params t P H A B p q u v z w) (price : H+6*P+p+A+2*v-15*t<0) :
    Counter 3 t := by
  obtain ⟨hl,ha,hh,hb,hm,hz⟩ := ranks s
  obtain ⟨hc,hd⟩ := outerRanks s (.inl rfl)
  obtain ⟨hf,hg⟩ := outerRanks s (.inr (.inl rfl))
  obtain ⟨hi,hj⟩ := outerRanks s (.inr (.inr rfl))
  have e := s.next;have k := s.c;have k1 := s.k;have k2 := s.z0
  have pay := (lower (facts s)).2.2.2.1
  have edge0 := clean hi hl hf (by decide) (by decide) (by simp only [cell];omega)
  have edge1 := pair hl hf hg rfl (by simp only [cell];omega) (by simp only [cell];omega)
  have edge2 := (pair hl hg hf rfl (by simp only [cell];omega) (by simp only [cell];omega)).rev
  have edge3 := clean hg hl hc (by decide) (by decide) (by simp only [cell];omega)
  have edge4 := pair hl hc hd rfl (by simp only [cell];omega) (by simp only [cell];omega)
  have edge5 := (pair hl hd hc rfl (by simp only [cell];omega) (by simp only [cell];omega)).rev
  have edge6 := clean hd hl ha (by decide) (by decide) (by simp only [cell];omega)
  have edge7 := clean hl ha hh (by decide) (by decide) (by simp only [cell];omega)
  have edge8 := clean ha hh ha (by decide) (by decide) (by simp only [cell];omega)
  have edge17 := pair hl hi hj rfl (by simp only [cell];omega) (by simp only [cell];omega)
  have edge18 := (pair hl hj hi rfl (by simp only [cell];omega) (by simp only [cell];omega)).rev
  have edge19 := clean hj hl hb (by decide) (by decide) (by simp only [cell];omega)
  have edge20 := clean hl hb hm (by decide) (by decide) (by simp only [cell];omega)
  have edge21 := clean hb hm hz (by decide) (by decide) (by simp only [cell];omega)
  have edge22 := clean hm hz hz (by decide) (by decide) (by simp only [cell];omega)
  have s0 := Segment.one edge0
  have s1 := s0.join (.one edge1)
  have s2 := s1.join (.one edge2)
  have s3 := s2.join (.one edge3)
  have s4 := s3.join (.one edge4)
  have s5 := s4.join (.one edge5)
  have s6 := s5.join (.one edge6)
  have s7 := s6.join (.one edge7)
  have s8 := s7.join (.one edge8)
  have s9 := s8.join (.one edge7.rev)
  have s10 := s9.join (.one edge6.rev)
  have s11 := s10.join (.one edge5.rev)
  have s12 := s11.join (.one edge4.rev)
  have s13 := s12.join (.one edge3.rev)
  have s14 := s13.join (.one edge2.rev)
  have s15 := s14.join (.one edge1.rev)
  have s16 := s15.join (.one edge0.rev)
  have s17 := s16.join (.one edge17)
  have s18 := s17.join (.one edge18)
  have s19 := s18.join (.one edge19)
  have s20 := s19.join (.one edge20)
  have s21 := s20.join (.one edge21)
  have s22 := s21.join (.one edge22)
  have s23 := s22.join (.one edge22.rev)
  have s24 := s23.join (.one edge21.rev)
  have s25 := s24.join (.one edge20.rev)
  have s26 := s25.join (.one edge19.rev)
  have s27 := s26.join (.one edge18.rev)
  have s28 := s27.join (.one edge17.rev)
  apply Failure.counter
  apply s28.closed
  simp only [cell]
  omega
end E612.Pairing
