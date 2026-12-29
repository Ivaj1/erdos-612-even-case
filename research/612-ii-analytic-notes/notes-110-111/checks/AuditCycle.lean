import YewAll
import WillowJoin

/- Additional checks for CX and CXI. We use the supplied contact lemmas
   and Yew.Long. Here the path carries its length and its sum of widths.
   It starts at the first A of C, with H₀ as the incoming neighbour. -/
namespace E612.NoteCX
open Large Yew
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000

def Strict41 (t : Int) : Prop :=
  ∃ (L X : Pt) (xs : List Pt), xs.length = 41 ∧ Scan 4 t L X xs L X ∧
    (xs.map Pt.a).sum < 164*t

def Path (t : Int) (L X Z R : Pt) (n : Nat) (s : Int) : Prop :=
  ∃ xs : List Pt, xs.length = n ∧ Scan 4 t L X xs Z R ∧ (xs.map Pt.a).sum = s

variable {t s : Int} {L X Y Z W : Pt} {n : Nat}

theorem start (c : Check 4 t L X Y) : Path t L X X Y 1 X.a :=
  ⟨[X], rfl, ⟨rfl,Y,c,rfl,rfl⟩, by simp⟩

theorem Path.next (p : Path t L X Y Z n s) (c : Check 4 t Y Z W) :
    Path t L X Z W (n+1) (s+Z.a) := by
  obtain ⟨xs,l,f,g⟩ := p
  have e : Scan 4 t Y Z [Z] Z W := ⟨rfl,W,c,rfl,rfl⟩
  exact ⟨xs++[Z], by simp [l], f.cat e, by simp [g]⟩

theorem lengthCheck {h f g i j P Q R S A B x y u v a b c e z w : Int}
    (r : Long t h f g i j P Q R S A B x y u v a b c e z w) : Strict41 t := by
  have ha := getRank r.left
  have hh := getRank r.big
  have hf := getRank r.little
  have hc := getRank r.narrow
  have hj := getRank r.center
  have hb := getRank r.low
  have hv := getRank r.high
  have hz := getRank r.last
  have ht := r.pb
  have hw := r.pc
  have hs := r.side
  have h0 := getRank r.e0
  have h1 := getRank r.e1
  have h2 := getRank r.e2
  have h3 := getRank r.e3
  have h4 := getRank r.e4
  have e0 := r.s0.width
  have e1 := r.s1.width
  have e2 := r.s2.width
  have e3 := r.s3.width
  obtain ⟨s0,t0⟩ := pairSpan r.s0 h0 h1 (by decide) (by decide)
  obtain ⟨s1,t1⟩ := pairSpan r.s1 h1 h2 (by decide) (by decide)
  obtain ⟨s2,t2⟩ := pairSpan r.s2 h2 h3 (by decide) (by decide)
  obtain ⟨s3,t3⟩ := pairSpan r.s3 h3 h4 (by decide) (by decide)
  have m0 := clean h0 ha hh (by decide) (by decide) (by simp only [cell]; omega)
  have m1 := clean ha hh hf (by decide) (by decide) (by simp only [cell]; omega)
  have m2 := clean hh hf hc (by decide) (by decide) (by simp only [cell]; omega)
  have m3 := clean hf hc hj (by decide) (by decide) (by simp only [cell]; omega)
  have m4 := clean hc hj hc (by decide) (by decide) (by simp only [cell]; omega)
  have l0 := clean ha h0 (getRank r.s0.first) (by decide) (by decide) (by simp only [cell]; omega)
  have l1 := clean (getRank r.s0.second) h1 (getRank r.s1.first) (by decide) (by decide) (by simp only [cell]; omega)
  have l2 := clean (getRank r.s1.second) h2 (getRank r.s2.first) (by decide) (by decide) (by simp only [cell]; omega)
  have l3 := clean (getRank r.s2.second) h3 (getRank r.s3.first) (by decide) (by decide) (by simp only [cell]; omega)
  have l4 := clean (getRank r.s3.second) h4 hb (by decide) (by decide) (by simp only [cell]; omega)
  have d0 := clean h4 hb hv (by decide) (by decide) (by simp only [cell]; omega)
  have d1 := clean hb hv hz (by decide) (by decide) (by simp only [cell]; omega)
  have d2 := clean hv hz hz (by decide) (by decide) (by simp only [cell]; omega)
  have p0 := ((((start m0).next m1).next m2).next m3).next m4
  have p1 := (((p0.next m3.rev).next m2.rev).next m1.rev).next m0.rev
  have p2 := (((p1.next l0).next s0).next t0).next l1
  have p3 := ((p2.next s1).next t1).next l2
  have p4 := ((p3.next s2).next t2).next l3
  have p5 := ((p4.next s3).next t3).next l4
  have p6 := ((p5.next d0).next d1).next d2
  have p7 := ((p6.next d2.rev).next d1.rev).next d0.rev
  have p8 := (((p7.next l4.rev).next t3.rev).next s3.rev).next l3.rev
  have p9 := ((p8.next t2.rev).next s2.rev).next l2.rev
  have p10 := ((p9.next t1.rev).next s1.rev).next l1.rev
  obtain ⟨xs,len,scan,sum⟩ := ((p10.next t0.rev).next s0.rev).next l0.rev
  refine ⟨_,_,xs,len,scan,?_⟩
  have d := r.balance
  rw [sum]
  simp only [cell]
  omega

theorem fortyOne (ht : 32 ≤ t) : Strict41 t := by
  have go (h f g i j : Int) (p : formula t h f g i j) : Strict41 t := by
    unfold formula at p
    exact lengthCheck p
  rcases (show 11*t%7≤2 ∨ 11*t%7=3 ∨ 11*t%7=4 ∨ 5≤11*t%7 by omega) with m|m|m|m
  · exact go _ _ _ _ _ (flat ht m)
  · exact go _ _ _ _ _ (rise ht m)
  · exact go _ _ _ _ _ (bump ht m)
  exact go _ _ _ _ _ (dip ht m)

theorem strictCounter (h : Strict41 t) : Counter 4 t := by
  obtain ⟨L,X,xs,len,sc,neg⟩ := h
  apply Failure.counter
  refine ⟨L,X,xs,by intro f; simp [f] at len,sc,?_⟩
  rw [len]
  omega

open HalfCore Willow

theorem netValue : bands 24 = 104 := by decide

theorem partialPass {v T : Seq} (pos : 0<n) (pv : per n v) (pt : per n T)
    (sub : ∀ i, 0 ≤ T i ∧ T i ≤ move v i) (k : Int) :
    possible v n k ↔ possible (rem v T) n k := by
  apply preserve pos pv _ k
  refine ⟨pt,fun i => ?_⟩
  have lo := sub i
  have hi := (special pv).2 i
  unfold safe at hi ⊢
  omega

#check @fortyOne
#check @partialPass
#print axioms start
#print axioms Path.next
#print axioms lengthCheck
#print axioms fortyOne
#print axioms strictCounter
#print axioms netValue
#print axioms partialPass
end E612.NoteCX
