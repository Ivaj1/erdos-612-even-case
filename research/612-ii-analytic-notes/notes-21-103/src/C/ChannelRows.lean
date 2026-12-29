import ChannelGrid
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

open HalfCore (per Checks)
open Boxes (Forms)
variable {i n : Nat} {h k C D K a0 b0 : Int}

variable {v j0 : Int} {u1 : Row}

theorem both (lo : 1≤k) (hi : k≤2*r) (h : y≤k*q)
    (l : x≤(2*r-k)*p) (f : z≤(2*r-k)*w) :
    ∃ i, Forms r x y z p q w i := by
  exact ⟨k,lo,hi,h,by omega,by omega,by rw [Int.mul_add];omega⟩

theorem small (h : 1≤q) (hr0 : 0≤r) (l : k≤r) (e : y≤r) : y≤(2*r-k)*q := by
  have := Int.mul_nonneg (show 0≤q-1 by omega) (show 0≤2*r-k by omega);grind

theorem limb (h : 9≤q) (l : k≤r) (hr : 188≤r) (e : y≤9*r) : y≤(2*r-k)*q := by
  have := Int.mul_nonneg (show 0≤q-9 by omega) (show 0≤2*r-k by omega);grind

def drop (r L x v : Int) : Row := ⟨L,x,27*r-L-x,v,9,16⟩
def lift (r D C v : Int) : Row := ⟨D+1,C+12,27*r-8-C-D,v,14,13⟩
def endRow (r L x v : Int) : Row := ⟨L,x,degree r,1,L+x,x+v⟩

structure Fit (t : Row) (r L x : Int) : Prop where
  first : t.l=L
  head : t.x=x
  inc : t.v=1
  mass : 9≤t.p
  side : x≤9*r

theorem dropJoin (hr : 188≤r) (hw : 1≤v) (hl : 1≤L) (hx : 6*r≤x) (hu : x≤9*r)
    (lo : 2*L≤r+6) (hk : x≤9*K) (kc : 7*K≤5*r+L)
    (f : Fit u1 r (L+7) (x-15)) : Joined r (drop r L x v) u1 := by
  obtain ⟨g,j,i,u,h⟩ := f
  have near : L≤(2*r-K)*v := small hw (by omega) (by omega) (by omega)
  have far : u1.x≤(2*r-(L+7))*u1.p := limb u (by omega) hr (by omega)
  unfold drop
  constructor
  all_goals simp only [degree,g,j,i]
  · omega
  · omega
  · omega
  · omega
  · refine ⟨K,by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [Int.mul_add];omega
  · refine ⟨2*r-(L+7),by omega,by omega,by omega,by omega,by omega,?_⟩
    rw [Int.mul_add];omega
  · exact both (k:=L+7) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem liftJoin (hr : 188≤r) (hw : 1≤v)
    (c : C=r-8+12*D) (b : r+4≤2*D) (e : 2*D≤r+5)
    (f : Fit u1 r D C) : Joined r (lift r D C v) u1 := by
  obtain ⟨g,j,i,u,h⟩ := f
  have near : D+1≤(2*r-D)*v := small hw (by omega) (by omega) (by omega)
  have far : u1.x≤(2*r-D)*u1.p := limb u (by omega) hr (by omega)
  unfold lift
  constructor
  all_goals simp only [degree,g,j,i]
  · omega
  · omega
  · omega
  · omega
  · exact both (k:=D) (by omega) (by omega) (by omega) near (by omega)
  · exact both (k:=2*r-D) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact both (k:=D) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem turn (hr : 188≤r)
    (ly : 1≤L ∧ L≤r) (xx : 6*r≤x ∧ x≤9*r) (yy : 1≤u1.l ∧ u1.l≤r)
    (xy : 6*r≤u1.x ∧ u1.x≤9*r) (j : u1.v=u1.l+u1.x) (h : 9≤u1.p)
    (dd : degree r≤32*(x+u1.l)) :
    Joined r (endRow r L x u1.l) u1 := by
  have f : degree r≤(2*r-1)*(x+u1.l) := by
    have := Int.mul_nonneg (show 0≤2*r-1-32 by omega) (show 0≤x+u1.l by omega);grind
  have b : u1.x≤(2*r-1)*u1.p := limb h (by omega) hr xy.2
  have g : x≤(2*r-32)*(L+x) := limb (by omega) (by omega) hr xx.2
  have v : u1.l≤(2*r-32)*u1.v := small (by omega) (by omega) (by omega) yy.2
  unfold endRow
  constructor
  all_goals dsimp only
  · unfold degree;omega
  · unfold degree;omega
  · omega
  · omega
  · exact both (k:=1) (by omega) (by omega) (by omega) (by omega) f
  · exact both (k:=32) (by omega) (by omega) (by omega) g v
  · exact both (k:=1) (by omega) (by omega) (by omega) f b
end E612.Channel
