import PineTrace
import SpruceExample

/- Links between the finite checks and the conditional theorems.
   Concrete price tables are checked separately by numerical programs. -/
namespace E612.NoteChecks
open Large HalfCore Quoin Juniper Pine

variable {r t h : Int} {W : Cost} {A B C : Box}

-- Each set can be enlarged by domination. In the direct check all sets
-- are exact, so the two inclusions are immediate.
def either (A B : Box) : Box := fun Y b R k => A Y b R k ∨ B Y b R k

theorem assemble (base : fence r t W) (single : Low r t W)
    (seed : includes (issue r t W) A) (forward : includes (send r t W A) B)
    (payA : accept r t h W A) (payB : accept r t h W B)
    (endB : ∀ Y b R k, ¬send r t W B Y b R k) :
    Rule r t h W (either A B) := by
  have pay : accept r t h W (either A B) := by
    rintro Y b R k (p|p)
    · exact payA _ _ _ _ p
    · exact payB _ _ _ _ p
  refine ⟨base,fun Y b R k d => ?_,single,?_,?_,?_⟩
  · obtain ⟨g,l,u,_⟩ := pay _ _ _ _ d
    exact ⟨g,l,u⟩
  · intro a X Y b xy p
    obtain ⟨R,k,j,v,w⟩ := seed _ _ _ _ ⟨a,X,xy,rfl,rfl,p⟩
    exact ⟨R,k,.inl j,v,w⟩
  · intro Y b R k e
    exact (pay _ _ _ _ e).2.2.2
  · rintro Z x L i (p|p) X Y b rfl xy l u j
    · obtain ⟨R,k,q,v,w⟩ := forward _ _ _ _ ⟨Z,X,L,i,p,xy,l,u,rfl,rfl,j⟩
      exact ⟨R,k,.inr q,v,w⟩
    · exact False.elim (endB Y b _ _ ⟨Z,X,L,i,p,xy,l,u,rfl,rfl,j⟩)

theorem atTwelve (base : fence 12 10 W) (single : Low 12 10 W)
    (seed : includes (issue 12 10 W) A) (forward : includes (send 12 10 W A) B)
    (payA : accept 12 10 15 W A) (payB : accept 12 10 15 W B)
    (endB : ∀ Y b R k, ¬send 12 10 W B Y b R k)
    (rim : aligned W (either A B)) :
    ¬Counter 12 10 ∧ Birch.Packing 12 10 ∧
    ∀ x y b n, Slate.hand x y b n → Slate.twin 3 x + Slate.twin 3 y ≤ 2*b := by
  have rule := assemble base single seed forward payA payB endB
  have neg := closed ⟨by decide,by decide⟩ rule (by decide)
  exact ⟨neg,(Birch.pack (by decide) (by decide)).mp neg,
    fun _ _ _ _ s => phaseThree rule (by decide) rim s⟩

theorem atSixteen (base : fence 16 9 W) (single : Low 16 9 W)
    (seed : includes (issue 16 9 W) A) (forward : includes (send 16 9 W A) B)
    (payA : accept 16 9 14 W A) (payB : accept 16 9 14 W B)
    (endB : ∀ Y b R k, ¬send 16 9 W B Y b R k) :
    ¬Counter 16 9 ∧ Birch.Packing 16 9 := by
  have neg := closed ⟨by decide,by decide⟩
    (assemble base single seed forward payA payB endB) (by decide)
  exact ⟨neg,(Birch.pack (by decide) (by decide)).mp neg⟩

theorem atThirty (base : fence 30 9 W) (single : Low 30 9 W) (mono : east 30 9 W)
    (seed : includes (issue 30 9 W) A) (ab : includes (send 30 9 W A) B)
    (bc : includes (send 30 9 W B) C)
    (payA : accept 30 9 14 W A) (payB : accept 30 9 14 W B) (payC : accept 30 9 14 W C)
    (stop : brake 30 9 W C) : ¬Counter 30 9 ∧ Birch.Packing 30 9 := by
  have neg := three ⟨by decide,by decide⟩ (by decide) base single mono seed ab bc payA payB payC stop
  exact ⟨neg,(Birch.pack (by decide) (by decide)).mp neg⟩

-- Site i+3 requests first from i+2 and last from i+4. Thus last i and
-- first (i+2) share the capacity at i+4, including in short periods.
open Spruce

theorem allocation {a u v : Seq} {n : Nat}
    (rank : 2 ≤ r) (pos : 0 < n) (pa : per n a) (pu : per n u)
    (wide : ∀ i, 1 ≤ a i) (hu : ∀ i, 0 < u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1))
    (ct : Checks r a u) (law : Law r a u v n) :
    (∀ i, 0 ≤ Spruce.first v i ∧ 0 ≤ last v i ∧
      Spruce.first v i + last v i = due v (i+2) ∧
      last v i + Spruce.first v (i+2) ≤ cash v (i+4)) ∧
    total (score v (pick v)) 0 n = total (hole v) 0 n := by
  obtain ⟨_,_,field⟩ := Briar.setUp rank pos pa pu wide hu tr ct
  refine ⟨fun i => ?_,(optimal field law).2.2⟩
  have s := small v i
  have p : 0 ≤ Spruce.rest v i := by rw [spare field law]; omega
  unfold Spruce.rest at p
  exact ⟨s.2.2.2.2.1, s.2.2.1, by unfold Spruce.first; omega, by omega⟩

theorem original {a u : Seq} {n : Nat}
    (rank : 2 ≤ r) (pos : 0 < n) (pa : per n a) (pu : per n u)
    (wide : ∀ i, 1 ≤ a i) (hu : ∀ i, 0 < u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1))
    (ct : Checks r a u) :
    Law r a u (bal r a u) n ∧
    (3*r-1)*(r*t*n-total a 0 n) =
      total (hole (bal r a u)) 0 n-total (Spruce.rest (bal r a u)) 0 n ∧
    ∀ i, 0 ≤ Spruce.rest (bal r a u) i := by
  obtain ⟨_,_,field⟩ := Briar.setUp rank pos pa pu wide hu tr ct
  exact ⟨origin field.toScalar,Spruce.exact field⟩

#print axioms assemble
#print axioms atTwelve
#print axioms atSixteen
#print axioms atThirty
#print axioms allocation
#print axioms original
end E612.NoteChecks
