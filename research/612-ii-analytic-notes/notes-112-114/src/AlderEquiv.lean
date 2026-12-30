import AlderSlots
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

def later (v : Seq) (i : Nat) := v (i+2)
theorem shift (v : Seq) (i m : Nat) :
    total (later v) i m=total v (i+2) m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [total,ih,show i+1+2=i+2+1 by omega];rfl

theorem rule (s : Data r t w) (ok : ¬Counter r t) :
    ∃ P, plans (later (raw r w)) (radius r) P ∧
    (∀ n, per n (raw r w) → per n P) := by
  have g (i m : Nat) : cut (later (raw r w)) i (radius r) m (radius r) := by
    unfold cut
    rw [show plus (later (raw r w))=later (plus (raw r w)) from rfl,
      show minus (later (raw r w))=later (minus (raw r w)) from rfl,shift,shift,
      show i+radius r+2=i+2+radius r by omega]
    exact radiusBound s ok i m
  obtain ⟨P,f,_,e⟩:=extremal g
  refine ⟨P,f,fun n h=>e n ?_⟩
  intro i;unfold later;rw [show i+n+2=i+2+n by omega,h]

theorem witness (hr : 2≤r) (ht : 1≤t) (tr : t≤r) (small : t≤21) (p : Counter r t) :
    ∃ (w : Nat → Pt) (n : Nat), Data r t w ∧ per n (raw r w) ∧ 0<total (raw r w) 0 n := by
  obtain ⟨n,a,u,k,ha,hu,size,pos,g,ct,m⟩:=p
  have f (i : Nat) : ∃ c, HalfCore.Contact r (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) c := ct i
  let c (i : Nat) := Classical.choose (f i)
  have hc (i : Nat) : HalfCore.Contact r (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) (c i) := Classical.choose_spec (f i)
  let v (i : Nat) : Pt := ⟨a i,u i,c (i+n-1)⟩
  have good (j : Nat) : Good r t (v j) := by
    have e:=hc (j+n-1)
    rw [show j+n-1+1=j+n by omega,ha,hu] at e
    unfold HalfCore.Contact at e
    have lo : 1≤c (j+n-1) := by
      by_cases l : c (j+n-1)≤0
      · have d := Int.mul_nonneg (show 0≤-c (j+n-1) by omega) (show 0≤u j by have :=pos j;omega)
        rw [Int.neg_mul] at d
        have :=size j;omega
      omega
    exact ⟨(size j).1,(size j).2,pos j,lo,e.2.2.1,e.1,e.2.1⟩
  have w : Quoin.line r t v := by
    intro i
    refine ⟨good _,g i,?_⟩
    have e:=hc (i+n)
    rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,ha,ha,ha,hu,hu,hu] at e
    simp only [Large.tax,v,show i+1+n-1=i+n by omega]
    exact e.2.2.2

  refine ⟨v,n,⟨⟨hr,ht⟩,tr,small,good,w⟩,?_,?_⟩
  · intro i; simp only [raw,v,ha i,hu i]
  have g0:=fromChecks hr k ha hu (fun i=>pos i) g ct
  change 0<total (bal r a u) 0 n
  rw [calcTotal g0 rfl]
  rw [Int.mul_comm r t]
  exact Int.mul_pos (by omega) (by omega)

theorem criterion (hr : 2≤r) (ht : 1≤t) (tr : t≤r) (small : t≤21) :
    ¬Counter r t ↔ ∀ w, Data r t w →
      ∀ i m, cut (later (raw r w)) i (radius r) m (radius r) := by
  constructor
  · intro h w g i m
    obtain ⟨P,e,_⟩:=rule g h
    have :=upper e i m;have :=e i;unfold gap at *;unfold cut;omega
  intro h p
  obtain ⟨w,n,g,f,z⟩:=witness hr ht tr small p
  obtain ⟨P,e,_,b⟩:=extremal (h w g)
  have s : per n (later (raw r w)) := by
    intro i;unfold later;rw [show i+n+2=i+2+n by omega,f]
  have :=noProfit e s (b n s)
  rw [shift,around f] at this;omega
end E612.Alder
