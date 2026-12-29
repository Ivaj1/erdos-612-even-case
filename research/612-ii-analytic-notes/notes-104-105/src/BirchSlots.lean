import BirchEquiv
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}

def Slots (r : Int) (v : Nat → Pt) (a : Seq) (e : Int) :=
  ∀ i, let z:=err r (v (i+1)) (v (i+2)) (v (i+3))
       let c:=2*r-(v (i+2)).k
       0<z → e≤total a i 5 ∧
        (c<z → e≤total a i 4 ∧ e≤total a (i+1) 4) ∧
        (2*c<z → e≤total a (i+1) 3)

theorem allocate (hr : 3≤r) (ht : t≤r+2) (h : Pairs r t n v)
    (p : ∀ i, 0≤a i) (s : Slots r v a 1) : allFunded r v a := by
  intro i
  have j := h.at3 (i+1)
  have c : 0≤2*r-(v (i+2)).k:=by have f:=j.gY.2.2.2.2.1;exact Int.sub_nonneg_of_le f
  rw [coupon hr ht j (p i) (p (i+1)) (p (i+2)) (p (i+3)) (p (i+4))]
  simp only [Nat.add_assoc,Nat.reduceAdd]
  intro z
  have f:=s i z
  simp only [total,Nat.add_assoc,Nat.reduceAdd] at f
  by_cases b : 0<a (i+1)+a (i+2)+a (i+3)
  · exact .inl b
  right
  have :=p i;have :=p (i+1);have :=p (i+2);have :=p (i+3);have :=p (i+4)
  by_cases k : err r (v (i+1)) (v (i+2)) (v (i+3))≤2*r-(v (i+2)).k
  · have q:=Int.mul_le_mul_of_nonneg_left (show 1≤a i+a (i+4) by omega) c
    rw [Int.mul_one] at q;omega
  have q:=Int.mul_le_mul_of_nonneg_left (show 2≤a i+a (i+4) by omega) c
  rw [Int.mul_comm _ 2] at q;omega

def sheets (r t : Int) := ∀ n v a, Pairs r t n v → Budget r t n v a →
  Slots r v a 1 → t*r*n≤total (cost v a) 0 n

theorem finite (hr : 3≤r) (ht : t≤r+2) :
    ¬Counter r t ↔ sheets r t := by
  constructor
  · exact fun c n v a h g p=>criterion.mp c n v a h g (allocate hr ht h g.nn p)
  intro i p
  obtain ⟨n,v,h,e,g⟩:=initial p
  have b:=(zeroPlan h e).1
  have k : Slots r v (fun _=>0) 1 := by
    intro j
    have f:=(testAt (h.at3 (j+1))).mp (e (j+1))
    exact fun z=>False.elim ((Int.not_lt.mpr f) z)
  exact (Int.not_le.mpr g) (i n v _ h b k)
end E612.Birch
