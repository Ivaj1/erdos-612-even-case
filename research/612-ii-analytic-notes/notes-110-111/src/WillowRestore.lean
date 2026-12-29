import WillowDrop
namespace E612.Willow
open HalfCore Spruce
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t k A B C D X Y Z M : Int} {a u w v x y R L T : Seq} {i j n : Nat}

def possible (v : Seq) (n : Nat) (k : Int) :=
  ∃ R L, Fit v R L n ∧ total (unpaid v R L) 0 n≤k

def turn (v : Seq) (j : Nat) : Seq :=fun i=>v (i+j)

theorem turnSum (p : per n v) (j : Nat) : total (turn v j) 0 n=total v 0 n := by
  have t (i m : Nat) : total (turn v j) i m=total v (i+j) m := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih => rw [total,total,ih,show i+1+j=i+j+1 by omega];rfl
  exact (t 0 n).trans (around p _)

theorem forward (p : possible v n k) (j : Nat) : possible (turn v j) n k := by
  obtain ⟨R,L,h,e⟩:=p
  refine ⟨turn R j,turn L j,⟨shiftPer h.pv j,shiftPer h.pr j,shiftPer h.pl j,
    fun i=>h.nr _,fun i=>h.nl _,fun i=>h.demand _,?_⟩,?_⟩
  · intro i
    unfold cash turn
    rw [show i+2+j=i+j+2 by omega,show i+1+j=i+j+1 by omega]
    exact h.reserve _
  have q:per n (unpaid v R L):=by intro i;unfold unpaid need;rw [h.pv,h.pr,h.pl]
  change total (turn (unpaid v R L) j) 0 n≤k
  rw [turnSum q];exact e

theorem lift (p : possible (rem v T) n k) (pv : per n v) (h : shield v T n) :
    possible (turn v 3) n k := by
  obtain ⟨R,L,c,b⟩:=p
  refine ⟨fun i=>R i+T (i+2),L,⟨shiftPer pv 3,?_,c.pl,?_,c.nl,?_,?_⟩,?_⟩
  · intro i;dsimp only
    rw [show i+n+2=i+2+n by omega,h.1,c.pr]
  · intro i;exact Int.add_nonneg (c.nr i) (h.2 (i+2)).1
  · intro i
    have q:=c.demand i;rw [(parts h i).1] at q
    change R i+T (i+2)+L i≤need v (i+3);omega
  · intro i
    have q:=c.reserve i;rw [(parts h (i+1)).2.1,show i+1+1=i+2 by omega] at q
    change R i+T (i+2)+L (i+2)≤cash v (i+1+3);omega
  have eq : unpaid (turn v 3) (fun i=>R i+T (i+2)) L=unpaid (rem v T) R L := by
    funext i;unfold unpaid;rw [(parts h i).1]
    change need v (i+3)-(R i+T (i+2))-L i=need v (i+3)-T (i+2)-R i-L i;omega
  rw [eq];exact b

theorem preserve (pos : 0<n) (pv : per n v) (h : shield v T n) (k : Int) :
    possible v n k ↔ possible (rem v T) n k := by
  constructor
  · rintro ⟨R,L,c,b⟩
    exact ⟨_,_,fitAfter c h,Int.le_trans (improves c h) b⟩
  intro p
  have id : turn (turn v 3) (3*n-3)=v := by
    funext i;unfold turn
    rw [show i+(3*n-3)+3=i+n*3 by omega,periodMul pv]
  have := forward (lift p pv h) (3*n-3)
  rw [id] at this;exact this

theorem free (p : B≤C-D) (q : 0≤B) (d : 0≤D) :
    transfer A B C D=B := by unfold transfer;omega

theorem must (p : A+C≤B) (q : 0≤A) (c : 0≤C) :
    transfer A B C D=C := by unfold transfer;omega

theorem tight (p : 0<B) (q : 0<C) :
    transfer A B C D=0 ↔ B≤A ∧ C≤D := by unfold transfer;omega


end E612.Willow
