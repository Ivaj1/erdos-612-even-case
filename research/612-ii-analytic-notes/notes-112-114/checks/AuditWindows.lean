import SprigRibbon
import ElmAll

/- Additional checks for CXII–CXIV. The witness below adapts Alder.witness
   to retain the period of the full points. The common-word calculation
   reuses the explicit Sprig cycle and its row lemmas. -/
namespace E612.NoteCXII
open HalfCore Large Alder
set_option maxHeartbeats 6500000
variable {r t : Int} {n m : Nat}

theorem cycleFromCounter (hr : 2≤r) (ht : 1≤t) (tr : t≤r) (small : t≤21) (p : Counter r t) :
    ∃ (w : Nat → Pt) (n : Nat), Data r t w ∧ 0 < n ∧ (∀ i, w (i+n) = w i) ∧ 0<total (raw r w) 0 n := by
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

  refine ⟨v,n,⟨⟨hr,ht⟩,tr,small,good,w⟩,k,?_,?_⟩
  · intro i
    exact samePt (good _) (good _) (ha i) (hu i)
  have g0:=fromChecks hr k ha hu (fun i=>pos i) g ct
  change 0<total (bal r a u) 0 n
  rw [calcTotal g0 rfl]
  rw [Int.mul_comm r t]
  exact Int.mul_pos (by omega) (by omega)

theorem fullTurn {f : Seq} (p : per n f) (i j : Nat) :
    total f (i+n) j = total f i j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => rw [total, total, p, show i+n+1 = i+1+n by omega, ih]

theorem periodicCriterion (hr : 2≤r) (ht : 1≤t) (tr : t≤r) (small : t≤21) :
    ¬Counter r t ↔ ∀ (w : Nat → Pt) (n : Nat), Data r t w → 0 < n →
      (∀ i, w (i+n) = w i) → ∀ i j, cut (raw r w) i (radius r) j (radius r) := by
  constructor
  · intro no w n h hn pw i j
    have hp : per n (plus (raw r w)) := by intro x; unfold plus raw; rw [pw]
    have hm : per n (minus (raw r w)) := by intro x; unfold minus raw; rw [pw]
    have a := radiusBound h no (i+n+n-2) j
    unfold cut at a ⊢
    rw [show i+n+n-2+2=i+n+n by omega,
        show i+n+n+radius r=i+radius r+n+n by omega,
        fullTurn hp, fullTurn hp (i+radius r), fullTurn hm, fullTurn hm i] at a
    exact a
  · intro cuts bad
    obtain ⟨w,n,g,hn,pw,gain⟩ := cycleFromCounter hr ht tr small bad
    have p : per n (raw r w) := by intro x; unfold raw; rw [pw]
    obtain ⟨P,plan,_,period⟩ := extremal (cuts w n g hn pw)
    exact (Int.not_lt.mpr (noProfit plan p (period n p))) gain

theorem allShort {k : Nat} (size : 3584*(k:Int)≤r) (lo : 1≤k) :
    ∃ w, Data r 9 w ∧ (∀ i,w (i+(84*k+4))=w i) ∧
      ∀ l, l ≤ 6*k → ¬cut (later (raw r w)) (1+(6*k-l)) l (72*k) l := by
  obtain ⟨w,g,p,fail⟩ := distance size lo (Nat.le_refl (6*k))
  simp only [Nat.sub_self,Nat.add_zero] at fail
  exact ⟨w,g,p,fun _ h c => fail (reserve h 1 _ c)⟩

theorem propagated (hr : 5 ≤ r) (s : Elm.Seed r t) (k : Nat) :
    Elm.UnitWord r (t+(4*r-2)*k) ∧ Counter r (t+(4*r-2)*k) := by
  have a := Elm.repeatSeed hr s k
  exact ⟨a, Elm.counter a⟩

end E612.NoteCXII

namespace E612.NoteCXIV
open Large HalfCore Sprig
open Alder (Data raw cut minus plus periodicList inside reserve)
set_option maxHeartbeats 6500000
variable {r : Int} {m : Nat}

theorem oneWord (size : 407*(m:Int)+23 ≤ r) (lo : 1 ≤ m) :
    ∃ w, Data r 9 w ∧ Alternate r w ∧ (∀ i, w (i+(6*m+6)) = w i) ∧
      ∀ k : Nat, 5*k ≤ m → ∀ P b l, Width P b → l ≤ 6*k →
        cut (adjusted (raw r w) P) (3+(6*k-l)) l (6*(m-2*k)) l →
        ((m:Int)-5*k)*(2*r+24)+88*k ≤ (6*(k:Int)+1)*b := by
  have hr : 256 ≤ r := by omega
  obtain ⟨w,g,p,e⟩ := periodicList hr (by simp [cycle,first]) (circle hr size lo)
  obtain ⟨x,_,q⟩ := money hr size (show 0+m≤m by omega)
  have len : (cycle r m).length = 6*m+6 := by
    simp only [cycle,List.length_append,x]; simp [first,last]; omega
  have alt := alternate (whole hr size lo) len p e
  rw [len] at p
  have cap := inside w (supply r) (first r m) (band r m 0 m) (last r m) e
  have eq : (fun j => supply r (w j)) = minus (raw r w) := by
    funext j; simp [minus,supply,raw]; omega
  rw [eq,x,q,show (first r m).length=2 by rfl] at cap
  refine ⟨w,g,alt,p,?_⟩
  intro k hk P b l hb hl fit
  let X := first r m ++ band r m 0 k
  let Y := band r m k (m-2*k)
  let Z := band r m (k+(m-2*k)) k ++ last r m
  have split : cycle r m = X++Y++Z := by
    have ch := chain r m 0 (k+(m-2*k)) k
    rw [show k+(m-2*k)+k=m by omega,chain r m 0 k (m-2*k),Nat.zero_add,Nat.zero_add] at ch
    simp only [cycle,X,Y,Z,ch,List.append_assoc]
  rw [split] at e
  have need := inside w (bill r) X Y Z e
  have leftLen : X.length = 2+6*k := by
    unfold X
    rw [List.length_append, (money hr size (show 0+k≤m by omega)).1]
    rfl
  have mid := money hr size (show k+(m-2*k)≤m by omega)
  have middleLen : Y.length=6*(m-2*k) := mid.1
  have middleBill : (Y.map (bill r)).sum=(m-2*k:Nat)*(5*r+16) := mid.2.1
  rw [leftLen,middleLen,middleBill,show 2+6*k+1=3+6*k by omega] at need
  change total (plus (raw r w)) _ _=_ at need
  have wide := reserve hl 3 _ fit
  rw [show 6*k = 2*(3*k) by omega] at wide
  have h := penalty hb wide
  rw [show 2*(3*k)=6*k by omega, show 6*k+6*(m-2*k)+6*k=6*m by omega,need,cap,
      show ((m-2*k:Nat):Int)=m-2*(k:Int) by omega,
      show ((3*k:Nat):Int)=3*(k:Int) by omega] at h
  grind

end E612.NoteCXIV

#check @E612.NoteCXII.periodicCriterion
#check @E612.NoteCXII.allShort
#check @E612.NoteCXII.propagated
#check @E612.NoteCXIV.oneWord
#print axioms E612.NoteCXII.cycleFromCounter
#print axioms E612.NoteCXII.fullTurn
#print axioms E612.NoteCXII.periodicCriterion
#print axioms E612.NoteCXII.allShort
#print axioms E612.NoteCXII.propagated
#print axioms E612.NoteCXIV.oneWord
