import AlderRows
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

theorem easy (hr : 256≤r) (hp : 1≤x) (hs : x≤54*r-18) (hx : x≤p) :
    Good r 9 (pt x p) ∧ (pt x p).k=1 := by
  have g:=ceil_spec hp (show 1≤p by omega)
  have e : num x p=1 := by
    by_cases b : 2≤num x p
    · have :=Int.mul_le_mul_of_nonneg_right (show 1≤num x p-1 by omega) (show 0≤p by omega)
      omega
    omega
  exact ⟨info hr hp (by omega) (by omega) (by omega),e⟩

theorem front (hr : 256≤r) (size : 256*(m:Int)≤r) (lo : j<m) :
    Good r 9 (left r m j) ∧ (left r m j).a=east r j-12 ∧
    (left r m j).k≤num (east r j+23) 2 := by
  unfold left
  split
  · rename_i e;subst j
    have g:=easy hr (x:=2*r-12) (p:=2*r-12+west r m 0) (by omega) (by omega) (by unfold west;omega)
    exact ⟨g.1,by simp [east,pt],by rw [g.2];unfold num east;omega⟩
  · unfold east
    exact ⟨info hr (by omega) (by omega) (by decide) (by unfold num;omega),rfl,by simp only [pt,num];omega⟩

theorem tail (hr : 256≤r) (size : 256*(m:Int)≤r) (lo : j<m) :
    Good r 9 (right r m (j+1)) ∧ (right r m (j+1)).a=west r m j-35 ∧
    (right r m (j+1)).k≤num (west r m j) 4 := by
  unfold right
  split
  · have g:=easy hr (x:=west r m m) (p:=east r m-12+west r m m)
      (by unfold west;omega) (by unfold west;omega) (by unfold east;omega)
    exact ⟨g.1,by simp only [west,pt];omega,by rw [g.2];unfold num west;omega⟩
  · unfold west
    exact ⟨info hr (by omega) (by omega) (by decide) (by unfold num;omega),
      by simp only [pt];omega,by simp only [pt,num];omega⟩

theorem live (hr : 256≤r) (size : 256*(m:Int)≤r) (ok : j+l≤m) :
    Scan r 9 (left r m j) (right r m j) (band r m j l) (left r m (j+l)) (right r m (j+l)) := by
  induction l generalizing j with
  | zero => exact ⟨rfl,rfl⟩
  | succ l ih =>
    have lo : j<m:=by omega
    obtain ⟨a,b,c⟩:=front hr size lo
    obtain ⟨p,q,e⟩:=tail hr size lo
    have g:=rowScan hr size (x:=west r m j) (y:=peakY r m) (z:=east r j)
      (by unfold west;omega) rfl (by unfold east;omega) (by unfold east west peakY;omega) a b c p q e
    have f : left r m (j+1)=pt (east r j+23) 2:=by
      simp only [left,Nat.succ_ne_zero,ite_false];congr 1;unfold east;omega
    have u : right r m j=pt (west r m j) 4:=by simp [right,show j≠m by omega]
    rw [←u,←f] at g
    rw [band,show j+(l+1)=j+1+l by omega]
    exact g.cat (ih (by omega))

theorem money (hr : 256≤r) (size : 256*(m:Int)≤r) (ok : j+l≤m) :
    (band r m j l).length=6*l ∧ ((band r m j l).map (bill r)).sum=l*(7*r+18) ∧
    ((band r m j l).map (supply r)).sum=l*(6*r-5) := by
  induction l generalizing j with
  | zero => simp [band]
  | succ l ih =>
    obtain ⟨a,b,c⟩:=ih (show j+1+l≤m by omega)
    obtain ⟨p,q⟩:=rowCost hr size (x:=west r m j) (y:=peakY r m) (z:=east r j)
      (by unfold west;omega) rfl (by unfold east;omega) (by unfold east west peakY;omega)
    have w : (row (west r m j) (peakY r m) (east r j)).length=6 := rfl
    simp only [band,List.length_append,List.map_append,List.sum_append,w,a,p,q,b,c,
      Int.natCast_succ,Int.add_mul,Int.one_mul];omega

theorem chain (r : Int) (m j l n : Nat) :
    band r m j (l+n)=band r m j l++band r m (j+l) n := by
  induction l generalizing j with
  | zero => simp [band]
  | succ l ih =>
    rw [show l+1+n=l+n+1 by omega,band,band,ih,List.append_assoc,
        show j+1+l=j+(l+1) by omega]
end E612.Alder
