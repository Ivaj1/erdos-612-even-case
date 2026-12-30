import SprigBarrier
namespace E612.Sprig
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

open Alder (Data cut raw later reserve ledger)

theorem distance (size : 2035*(k:Int)+23≤r) (lo : 1≤k) (short : l≤6*k) :
    ∃ w, Data r 9 w ∧ Alternate r w ∧ (∀ i,w (i+(30*k+6))=w i) ∧
      ¬cut (later (raw r w)) (1+(6*k-l)) l (18*k) l := by
  obtain ⟨w,g,a,p,_,_,_,h⟩:=obstruction (r:=r) (m:=5*k) (k:=k) (by omega) (by omega)
    (by omega) (by omega)
  rw [show 6*(5*k)+6=30*k+6 by omega] at p
  rw [show 6*(5*k-2*k)=18*k by omega] at h
  exact ⟨w,g,a,p,fun c=>h (reserve short 1 _ c)⟩

theorem load (size : 407*(m:Int)+23≤r) (lo : 1≤m) :
    ∃ w, Data r 9 w ∧ Alternate r w ∧ (∀ i,w (i+(6*m+6))=w i) ∧
    total (raw r w) 3 (6*m)=m*(2*r+24) := by
  obtain ⟨w,g,a,p,c,b,_⟩:=obstruction (r:=r) (m:=m) (k:=0) (by omega) size lo (by omega)
  refine ⟨w,g,a,p,?_⟩
  have e:=(ledger (raw r w) 3 (6*m)).1
  rw [b,c] at e
  grind
end E612.Sprig
