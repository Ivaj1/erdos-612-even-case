import AspenEdge
import AspenProfile
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


theorem walk (f:Int→Int) (a : 0≤i) (b : i≤j)
    (step : ∀k, i≤k → k<j → f k≤f (k+1)) : f i≤f j := by
  suffices ∀m:Nat, ∀k:Int,i≤k → k≤j → k≤m → f i≤f k from
    this j.toNat j b (by omega) (by omega)
  intro m;induction m with
  | zero => intro k l v q;rw [show k=i by omega];omega
  | succ m ih =>
    intro k l v q
    by_cases u : k=i
    · rw [u];omega
    have :=step (k-1) (by omega) (by omega)
    rw [show k-1+1=k by omega] at this
    exact Int.le_trans (ih _ (by omega) (by omega) (by omega)) this

theorem growth (r h : Int) (p : 0≤i) (q : i≤j) :
    area r h i≤area r h j ∧ area r h j-area r h i≤18000*(j-i) := by
  constructor
  · apply walk (area r h) p q
    intro k l v;have := areaStep r h (show 0≤k by omega);have := rateRange r h k;omega
  have t:=walk (fun k=>18000*k-area r h k) p q (by
    intro k l v;have := areaStep r h (show 0≤k by omega);have := rateRange r h k;omega)
  omega

theorem ranges (r h : Int) (p : 0≤D) : 0≤area r h D ∧ area r h D≤18000*D := by
  have :=growth r h (i:=0) (by omega) p;rw [areaZero] at this;omega
theorem mono (r : Int) (p : 0≤D) (q : b≤h) : area r h D≤area r b D := by
  have :=walk (fun k=>area r b k-area r h k) (i:=0) (by omega) p (by
    intro k l v;have :=areaStep r h l;have :=areaStep r b l;have :=lower r k q;omega)
  rw [areaZero,areaZero] at this;omega

theorem savings (hr : 200≤r) (sc : Scalar r) (a : 0<B) (b : B≤A) (p : 0≤h)
    (q : h≤180000*r) (f : h≤alt r A B)
    (y : C=area r h (width A B)+3000*(h-alt r A B)) : Safe r A B C := by
  have u:=sc h p q
  have v:=exactAlt r A B
  have e:=(limits hr a b).1
  by_cases l : 56000*r≤width A B
  · have :=walk (fun k=>1800*k-area r h k) (by omega) l (by
      intro k i j;have :=areaStep r h (show 0≤k by omega);have :=tail hr i h;omega)
    left;unfold bend at *;omega
  right;refine ⟨by omega,?_⟩
  by_cases o : h≤110000*r
  · have :=walk (fun k=>area r h k-bend r k+1000*k) e (show width A B≤56000*r by omega) (by
      intro k i j
      have :=areaStep r h (show 0≤k by omega)
      have :=(least r h k).1.2.2.1 o
      have :=(kink hr k).1
      omega)
    left;unfold bend at *;omega
  right;have :=growth r h e (show width A B≤56000*r by omega);omega

end E612.Aspen
