import CrestFine
namespace E612.Crest
open E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i m : Int} {n : Nat}
variable {H J K M N : Pt} {a p q : Int}
variable {n₀ v₀ h₀ h k l o s u : Int}

def seg (r i : Int) : Nat → List Pt
| 0 => []
| n+1 => pt r i :: seg r (i+1) n

theorem length (r i : Int) (n : Nat) : (seg r i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ _ ih => simp [seg,ih]

theorem cost (r i : Int) (n : Nat) :
    fee r 9 (seg r i n)=book r (i+n)-book r i := by
  induction n generalizing i with
  | zero => simp [seg,fee]
  | succ n ih =>
    have e:=cat r 9 [pt r i] (seg r (i+1) n)
    change fee r 9 ([pt r i]++seg r (i+1) n)=_
    rw [e,ih,Int.natCast_succ,
      show i+(↑n+1)=i+1+n by omega]
    have :=(rules r i).2;simp [fee,pt];omega

theorem scan (rank : 400*m≤r) (p : 1≤m) (l : 1≤i) (e : i+n≤6*m) :
    Scan r 9 (pt r (i-1)) (pt r i) (seg r i n) (pt r (i+n-1)) (pt r (i+n)) := by
  induction n generalizing i with
  | zero => simp [seg,Scan]
  | succ n ih =>
    have g:=ih (show 1≤i+1 by omega) (by omega)
    rw [show i+1-1=i by omega,show i+1+↑n=i+↑(n+1) by omega] at g
    exact ⟨rfl,_,checks rank p l (by omega),g⟩

theorem light (rank : 400*m≤r) (p : 1≤m) (l : 0≤i) (e : i≤6*m) (o : i%2=1) :
    side r 9 (pt r i) := by
  have :=position rank p l e
  exact ⟨this.1,by omega⟩

theorem alternates (rank : 400*m≤r) (p : 1≤m) (l : 1≤i)
    (e : i+n≤6*m) (o : i%2=1) (v : n%2=1) : Alt r (seg r i n) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    have f:=(light rank p (by omega) (by omega) o).2
    cases n with
    | zero => contradiction
    | succ n =>
      cases n with
      | zero => exact .one f
      | succ n =>
        have u:=(position rank p (show 0≤i+1 by omega) (by omega)).2.2.mp (by omega)
        have y:=ih n (by omega) (show 1≤i+1+1 by omega) (by omega) (by omega) (by omega)
        cases n with
        | zero => contradiction
        | succ j => rw [seg] at y;exact .cons f u y

theorem sectionCost (rank : 400*m≤r) (pos : 1≤i) (o : 0<n) (stop : i+n≤6*m)
    (a : 0≤k) (e : 10*k≤11*r)
    (u : Route r 9 k (wave r (i-1)) (wave r i) (wave r (i+n-1)) (wave r (i+n)) n₀ b)
    (w : n₀<n) : fee r 9 (seg r i n)<b := by
  rw [cost];exact noBypass rank pos (by omega) stop a e u (by omega)
end E612.Crest
