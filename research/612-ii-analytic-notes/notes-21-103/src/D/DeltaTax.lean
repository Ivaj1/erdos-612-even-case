import PairArc
import LargeCounter
namespace E612.Delta
open Large Pairing
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {t P H A B p q u v z w x y f g : Int} {L X Y : Pt}

theorem shared (l : rank t L 1) (a : rank t X 2) (b : rank t Y 5)
    (link : L.a+X.a+Y.a=t*(3*3-1)+X.u) (link2 : X.a+Y.a+X.a=t*(3*3-1)+Y.u)
    (cap : X.a+Y.a ≤ 2*X.u+4*Y.u) (cap2 : Y.a+2*(X.a-X.u)≤5*Y.u) :
    Check 3 t L X Y ∧ Check 3 t X Y X := by
  have i:=a.2;have j:=b.2;have h:=l.2
  by_cases k : X.k+Y.k≤6
  · exact ⟨exactEdge a.1 l.1 b.1 (by omega) k link, exactEdge b.1 a.1 a.1 (by omega) (by omega) link2⟩
  have ix:X.k=2:=by omega
  have iy:Y.k=5:=by omega
  have bx:=a.1.2.2.2.2.2.2
  have byy:=b.1.2.2.2.2.2.2
  rw [ix] at bx
  rw [iy] at byy
  refine ⟨⟨a.1,link,?_⟩,⟨b.1,link2,?_⟩⟩
  · rw [Good.zero l.1 (by omega)]
    unfold tax
    rw [ix,show (2: Int)*3-2=4 by decide]
    omega
  unfold tax
  rw [iy,show (2: Int)*3-5=1 by decide]
  omega

def usable (t x p i : Int) := 1≤x ∧ x≤16*t ∧ 1≤p ∧ x≤i*p ∧ i≤6
theorem getRank {i : Int} (h : usable t x p i) : rank t (cell x p) i :=
  amount h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

structure Short (t P H A B p q u v z w : Int) : Prop where
  next : B=8*t+3*H-3*P-A
  c : q=p+A-H
  k : z=H+v-u
  z0 : w=v+z-B
  pay : 8*t-H≤5*P
  budget : 8*t+3*H≤5*p+4*A ∧ p≥H
  raw : usable t H H 1 ∧ usable t A p 2 ∧ usable t (8*t-H+p-A) q 5 ∧
    usable t B u 2 ∧ usable t (8*t-H+u-B) v 4 ∧ usable t z w 2
  side : ∀ x, x=A+(P-H) ∨ x=A+2*(P-H) ∨ x=B+(P-H) →
    usable t x P 5 ∧ usable t (8*t+P-H-x) P 5

theorem sideRanks (s : Short t P H A B p q u v z w)
    (d : x=A+(P-H) ∨ x=A+2*(P-H) ∨ x=B+(P-H)) :
    rank t (cell x P) 5 ∧ rank t (cell (8*t+P-H-x) P) 5 :=
  ⟨getRank (s.side x d).1,getRank (s.side x d).2⟩
end E612.Delta
