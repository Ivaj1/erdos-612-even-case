import Reach
import Combination
namespace E612.Spine
open Seams Ledger Mixed Charges
open scoped Classical
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r : Int} {a u : Ledger.Seq} {i j k n l : Nat}

open Cycle
variable {t m : Nat}

structure Fault (s : Scale r) (a u : Ledger.Seq) (n i l m t : Nat) : Prop where
  size : l+m+t+2≤n
  route : Island r a i (l+m+t)
  physical : walk (claim r a u) i (l+m+t+2)<0
  middle : Span r a u (i+3) l m t
  paid : 0≤debit r a u (i+3+3*l) m
  kept : 0≤profit s a u (i+3+3*l) m
  joint : lossL s a u (i+3) l + profit s a u (i+3+3*l) m +
      lossR s a u (i+3+3*l+3*m) t ≤ -4*s.M
  failure :
    (lossL s a u (i+3) l<0 ∧ brief r u (i+3) l ∧
      0<diff a (i+3+3*l) ∧ ¬gate r a (i+3)) ∨
    (lossR s a u (i+3+3*l+3*m) t<0 ∧ brief r u (i+3+3*l+3*m) t ∧
      diff a (i+3+3*l+3*m)<0 ∧ ¬gate r a (i+3+3*l+3*m+3*t))

theorem fault (w : Word r a u) (s : Scale r) (d : Period n a) (c : Period n u)
    (bad : sum n (widths a)<(n:Rat)*9*r) : ∃ i l m t, Fault s a u n i l m t := by
  obtain ⟨i,k,sz,h,z,e⟩ := extract w s d c bad
  obtain ⟨l,m,t,rfl,b⟩ := split w h.middle e
  have first : chain r a (i+3) l := fun j u => h.middle j (by omega)
  have center := segment (l:=l) (m:=m) h.middle (by omega)
  have last : chain r a (i+3+3*l+3*m) t := by
    rw [show i+3+3*l+3*m=i+3+3*(l+m) by omega]
    exact segment h.middle (by omega)
  have pay := paired w s center b.gateL b.gateR
  have p := nonneg w s center
  have v : 4*s.M*debit r a u (i+3) (l+m+t)≤ -4*s.M := by
    have hm := s.pos
    have := Int.mul_le_mul_of_nonneg_left (show debit r a u (i+3) (l+m+t)≤ -1 by omega)
      (show 0≤4*s.M by omega)
    grind
  rw [whole] at v
  refine ⟨i,l,m,t,sz,h,z,b,pay,p,v,?_⟩
  by_cases left : lossL s a u (i+3) l<0
  · exact .inl ⟨left,lengthL w s first b.before b.gateL left⟩
  have hm := s.pos
  have right : lossR s a u (i+3+3*l+3*m) t<0 := by omega
  exact .inr ⟨right,lengthR w s last b.after b.gateR right⟩

theorem fromChecks (s : Scale r) (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (d : Period n a) (c : Period n u)
    (bad : HalfCore.total a 0 n<9*r*n) : ∃ i l m t, Fault s a u n i l m t := by
  apply fault (Balance.fromPhysical hr ha hu tr cc) s d c
  have := Rat.intCast_lt_intCast.mpr bad
  rw [Excursion.convert]
  grind

theorem enough (s : Scale r) (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (d : Period n a) (c : Period n u)
    (balance : ∀ i l m t, l+m+t+2≤n → Island r a i (l+m+t) → Span r a u (i+3) l m t →
      0≤lossL s a u (i+3) l + lossR s a u (i+3+3*l+3*m) t) :
    9*r*n≤HalfCore.total a 0 n := by
  by_cases z : HalfCore.total a 0 n<9*r*n
  · obtain ⟨i,l,m,t,v⟩ := fromChecks s hr ha hu tr cc d c z
    have := balance i l m t v.size v.route v.middle
    have := v.kept; have := v.joint; have := s.pos
    omega
  omega
end E612.Spine
