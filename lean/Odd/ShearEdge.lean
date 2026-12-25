import Odd.ShearBridge
import Odd.HexCombine

/-! The two endpoints of a backward step use their own unit triangles.
No continuity of labels, or equality of slopes at a boundary, is used. -/
namespace E612.Odd.Shear
open Grid Mesh Hex Finset
open Joint (Sheet)
set_option maxHeartbeats 2800000

variable {ρ : Plan} {r c e f u w : ℕ} {a b g : ℤ}

def width (ρ : Plan) (w : ℕ) : ℤ :=
  spanCost ρ.s+((ρ.s.t:ℤ)-w)*33423

theorem coupons (T : Sheet ρ.s) (fits : Fitted T) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (hw : 1 ≤ w) (low : w < ρ.s.t) (hw' : e ≤ 2*r*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w)
    (ha : -(ρ.radius:ℤ) ≤ a ∧ a ≤ ρ.radius)
    (hb : -(ρ.radius:ℤ) ≤ b ∧ b ≤ ρ.radius)
    (hg : -(ρ.radius:ℤ) ≤ g ∧ g ≤ ρ.radius)
    (abc : a+b+g=0) :
    let m := unit ρ.params r
    let y := trans ρ e b
    let F := trans ρ f g
    let z := F-8544*(w-(ρ.s.t:ℤ))
    let C : ℤ := ρ.s.budget+ρ.s.credit w
    2*label T m y z w ≤ width ρ w+C+(idx m y z+y/m-2847)*rate ρ.s ∧
    C+2*((ρ.s.t:ℤ)-w)*(65536+slope T.P (y/m) (idx m y F))+
      (idx m y F+y/m-2847)*rate ρ.s ≤ width ρ w+2*label T m y F w := by
  let m := unit ρ.params r
  let x := trans ρ c a
  let y := trans ρ e b
  let F := trans ρ f g
  let z := F-8544*((w:ℤ)-ρ.s.t)
  have hm : 0 < m := Mesh.unit_pos hp.1 hr
  have heq : x+y+z=m*ρ.params.n := by
    have h₀ : 2 ≤ ρ.rank := hp.1.2.1
    have e₁ : (c:ℤ)+e+f = ρ.s.t*(3*(r:ℤ)-1)+w := by
      rw [← show (↑(3*r-1:ℕ):ℤ)=3*(r:ℤ)-1 by omega]
      exact_mod_cast eq
    unfold z F x y Hex.trans m Mesh.unit
    simp only [Plan.params, Nat.cast_ofNat]
    linarith only [congrArg (fun q => q*(2848:ℤ)) e₁,abc]
  have tmax := hp.2.1.2.1
  have dx' := displaced hp ha.1 c
  have dy' := displaced hp hb.1 e
  have df' := displaced hp hg.1 f
  have lx : 0 < x := by unfold x; omega
  have ly : 0 < y := by unfold y; omega
  have lf : 0 < F := by unfold F; omega
  have lt : F ≤ z := by unfold z;omega
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=ρ.params) hm ly.le (lf.le.trans lt)
    (by omega : y+z < m*ρ.params.n)
  obtain ⟨_,_,ho,ho'⟩ := region (p:=ρ.params) hm ly.le lf.le (by omega : y+F < m*ρ.params.n)
  have adm : y/m ≤ Joint.single ρ.s w := by
    apply Hex.allow hp hr (hp.2.2.2.1 ⟨w,by omega⟩ hw) (one_dvd _)
    have ey : y%m+m*(y/m) = 8544*(e:ℤ)+2848*ρ.offset+3*b := Int.emod_add_mul_ediv y m
    have hrw : (e:ℤ) ≤ 2*(r:ℤ)*w := by exact_mod_cast hw'
    have hb' := hb.2
    unfold Plan.radius at hb'
    change m*(y/m) ≤ _
    push_cast at hb' ⊢
    linarith only [ey,(Grid.rem hm y).1,hrw,hb']
  have s := fits hj hj' hl hl' hw low adm
  have d := fits hj hj' ho ho' hw low adm
  dsimp only [label,width]
  rw [show min (36:ℤ) w = w by omega]
  exact ⟨s.1,d.2⟩

end E612.Odd.Shear
