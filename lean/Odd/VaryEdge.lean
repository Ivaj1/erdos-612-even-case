import Odd.ReserveTest

/-! Strengthen the transfer inside each cell. A boundary pair may use
the reserve of any cell between its endpoints. Based on ReserveEdge. The local credit and boundary charge are independent inputs. -/
namespace E612.Odd.Vary
open Grid Mesh Hex
open Joint (Sheet)
open Reserve (rate Extra)
set_option maxHeartbeats 3800000

structure Tariff where
  credit : ℕ → ℕ
  toll : ℕ → ℤ

def fee (ρ : Plan) (M : Tariff) (w : ℕ) : ℤ := (ticks ρ w:ℤ)*(8544*M.toll w+585888)

def Paid (ρ : Plan) (M : Tariff) : Prop :=
  36 ≤ ρ.reach ∧ 0 ≤ ρ.bias ∧ 0 < scale ρ ∧
  ∀ w : Fin 36, 0 < w.val →
    (2*(ρ.radius:ℤ)+1)*fee ρ M w.val ≤
      area ρ*(8544*M.credit w.val)+ρ.bias*((w.val:ℤ)-ρ.s.t)

instance (ρ : Plan) (M : Tariff) : Decidable (Paid ρ M) := by unfold Paid; infer_instance

def Fund (ρ : Plan) (M : Tariff) (T : Sheet ρ.s) (E : Extra) : Prop :=
  ∀ {j l u : ℤ} {w : ℕ}, 0 ≤ j → j < 2848 → 0 ≤ l → l < 5695-2*j →
    1 ≤ u → u ≤ 36 → 1 ≤ w → w < 36 → Joint.admits ρ.s j l u w →
    let A := T.G (ix ρ.s.params j l) (2*j+l%2) u
    let S (h : ℤ) := ((w:ℤ)-ρ.s.t)*(65536+slope T.P j h)
    let I := orient (up ρ w)
    A-T.G j l w+M.credit w + E j l w ≤ S l ∧
    ∀ (h v : ℤ), w ≠ ρ.s.t → 0 ≤ h → h < 5695-2*j → I l ≤ I v → I v ≤ I h →
      I h - I l ≤ 2 →
      A-T.G j h w+M.credit w+E j v w-(M.toll w + rate ρ w*E j v w) ≤
        min (S l) (S h)

variable {M : Tariff} {ρ : Plan} {r c e f u w : ℕ} {a b g g' : ℤ}

theorem border {E : Extra} (T : Sheet ρ.s) (fit : Fund ρ M T E) (small : w < 36) (hp : Safe ρ) (hr : ρ.rank ≤ r)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (hw' : e ≤ 2*r*w)
    (weight : (c:ℤ)*w+(e:ℤ)*u ≤ 2*(r:ℤ)*u*w)
    (eq : c+e+f = ρ.s.t*(3*r-1)+w)
    (ha : -(ρ.radius:ℤ) ≤ a ∧ a ≤ ρ.radius)
    (hb : -(ρ.radius:ℤ) ≤ b ∧ b ≤ ρ.radius)
    (hg : -(ρ.radius:ℤ) ≤ g ∧ g ≤ ρ.radius)
    (abc : a+b+g=0)
    (hg' : -(ρ.radius:ℤ) ≤ g' ∧ g' ≤ ρ.radius)
    (ha' : -(ρ.radius:ℤ) ≤ -b-g' ∧ -b-g' ≤ ρ.radius) :
    let m := Mesh.unit ρ.params r
    let x := Hex.trans ρ c a
    let y := Hex.trans ρ e b
    let F := Hex.trans ρ f g
    let z := F-8544*(w-(ρ.s.t:ℤ))
    let A := Hex.label T m x y u
    let W := Hex.trans ρ f g'
    let i := idx m y z
    let j := idx m y W
    let D := E (y/m)
    let I := orient (up ρ w)
    A-Hex.label T m y z w+M.credit w + D i w ≤
        ((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) i) ∧
    ∀ v : ℤ, w ≠ ρ.s.t → I i ≤ I v → I v ≤ I j → I j-I i ≤ 2 →
      A-Hex.label T m y W w+M.credit w+D v w-(M.toll w + rate ρ w*D v w) ≤
        min (((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) i)) (((w:ℤ)-ρ.s.t)*(65536+slope T.P (y/m) j)) := by
  let m := Mesh.unit ρ.params r
  let x := Hex.trans ρ c a
  let y := Hex.trans ρ e b
  let F := Hex.trans ρ f g
  let K := (8544:ℤ)
  let z := F-K*(w-(ρ.s.t:ℤ))
  have hm : 0 < m := unit_pos hp.1 hr
  have heq : x+y+z=m*(ρ.params.n:ℤ) := by
    have h₀ : 2 ≤ ρ.rank := hp.1.2.1
    have e₁ : (c:ℤ)+e+f = ρ.s.t*(3*(r:ℤ)-1)+w := by
      rw [← show (↑(3*r-1:ℕ):ℤ)=3*(r:ℤ)-1 by omega]
      exact_mod_cast eq
    unfold z F x y Hex.trans K m Mesh.unit
    simp only [Plan.params, Nat.cast_ofNat]
    linarith only [congrArg (fun q => q*(2848:ℤ)) e₁,abc]
  have dx : 0 < x%m := congruence (phase hp a c) hm
  have dy : 0 < y%m := congruence (phase hp b e) hm
  have dz : 0 < z%m := by
    apply congruence _ hm
    have e₁ : x%3=1 := phase hp a c
    have e₂ : y%3=1 := phase hp b e
    have e₃ : m*(ρ.params.n:ℤ) = 3*((3*(ρ.s.t:ℤ)*r+ρ.offset)*2848) := by
      unfold m Mesh.unit Plan.params; push_cast; ring
    omega
  let A := T.G (x/m) (idx m x y) (min (36:ℤ) u)
  let W := Hex.trans ρ f g'
  have tmax := hp.2.1.2.1
  have dx' := displaced hp ha.1 c
  have dy' := displaced hp hb.1 e
  have df' := displaced hp hg.1 f
  have lx : 0 < x := by unfold x; omega
  have ly : 0 < y := by unfold y; omega
  have lz : 0 < z := by unfold z F K; omega
  obtain ⟨hj,hj',hl,hl'⟩ := region (p:=ρ.params) hm ly.le lz.le (by linarith only [heq,lx] : y+z < m*(ρ.params.n:ℤ))
  obtain ⟨co,ci,ex⟩ := coordinates (p:=ρ.params) hm heq dx dy dz
  have feas := feasible hp hr hu hw (by omega) hw' weight ha.2 hb.2 hg.1 abc (x:=x) (y:=y) rfl rfl co ex
  have hA : A = T.G (ix ρ.s.params (y/m) (idx m y z)) (2*(y/m)+idx m y z%2) (min (36:ℤ) u) := by
    unfold A; change x/m = ix ρ.s.params (y/m) (idx m y z) at co; rw [co,ci]
  have lw : 0 ≤ W := by have := displaced hp hg'.1 f; unfold W; omega
  have ends : y+W < m*ρ.params.n := by
    have d' := displaced hp ha'.1 c
    have e : x+z=Hex.trans ρ c (-b-g')+W-8544*((w:ℤ)-ρ.s.t) := by
      unfold x z F W K Hex.trans
      omega
    omega
  obtain ⟨_,_,hlW,hW⟩ := region (p:=ρ.params) hm ly.le lw ends
  have tr := fit hj (by simpa [Plan.params] using hj') hl (by simpa [Plan.params] using hl')
    (by omega : (1:ℤ) ≤ min (36:ℤ) u) (by omega) hw small feas
  rw [← hA] at tr
  dsimp only
  unfold Hex.label
  rw [show min (36:ℤ) w = w by omega]
  exact ⟨tr.1,fun v dif => tr.2 (idx m y W) v dif hlW (by simpa [Plan.params] using hW)⟩

end E612.Odd.Vary
