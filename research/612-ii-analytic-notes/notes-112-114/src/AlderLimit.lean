import AlderBarrier
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

theorem reserve {L l : Nat} (b : l≤L) (i m : Nat) (h : cut v (i+(L-l)) l m l) :
    cut v i L m L := by
  unfold cut at *
  rw [show i+(L-l)+l=i+L by omega] at h
  exact Int.le_trans h (sub (minus v) (fun _=>Int.le_max_left _ _) (by omega) (by omega))

theorem distance (size : 3584*(k:Int)≤r) (lo : 1≤k) (short : l≤6*k) :
    ∃ w, Data r 9 w ∧ (∀ i,w (i+(84*k+4))=w i) ∧
      ¬cut (later (raw r w)) (1+(6*k-l)) l (72*k) l := by
  obtain ⟨w,g,p,_,_,h⟩:=obstruction (r:=r) (m:=14*k) (k:=k) (by omega) (by omega)
    (by omega) (by omega)
  rw [show 6*(14*k)+4=84*k+4 by omega] at p
  rw [show 6*(14*k-2*k)=72*k by omega] at h
  exact ⟨w,g,p,fun c=>h (reserve short 1 _ c)⟩

theorem load (size : 256*(m:Int)≤r) (lo : 1≤m) :
    ∃ w, Data r 9 w ∧ (∀ i,w (i+(6*m+4))=w i) ∧
    total (raw r w) 3 (6*m)=m*(r+23) := by
  obtain ⟨w,g,p,c,b,_⟩:=obstruction (r:=r) (m:=m) (k:=0) (by omega) size lo (by omega)
  refine ⟨w,g,p,?_⟩
  have e:=(ledger (raw r w) 3 (6*m)).1
  rw [b,c] at e
  grind

theorem casesNine {r : Int} (h : 16≤r) :
    ¬ Counter r 9 ↔ ∀ w, Data r 9 w →
      ∀ i m, cut (later (raw r w)) i (radius r) m (radius r) :=
  criterion (by omega) (by decide) (by omega) (by decide)

theorem casesTwelve :
    ¬ Counter 12 10 ↔ ∀ w, Data 12 10 w →
      ∀ i m, cut (later (raw 12 w)) i (radius 12) m (radius 12) :=
  criterion (by decide) (by decide) (by decide) (by decide)
end E612.Alder
