import Odd.WeaveSpend
import Odd.WeaveTree
import Odd.AdaptiveGlobal

/-! Read the same label at both ends of a transfer. The checked interval
has no dependency on the rank apart from the scalar safety hypothesis. -/
namespace E612.Odd.Weave.Rated
open Adaptive Hex
open E612.Words
open Vary (Tariff)
set_option maxHeartbeats 3000000

def labels (d : Data) : Link.Codes := fun j l w => dig (lab (cell d j l)) (w-1)
def rooms (d : Data) : Link.Codes := fun j l w => room d (cell d j l) w

variable {ρ : Plan} {M : Tariff} {F : Book} {P : Book} {d : Data} {T : Grid.Surface} {j l u : ℤ} {w : ℕ}

theorem located (sz : Sound (rates ρ M F)) (anc : Anchor P) (chart : Chart (rates ρ M F) P d 0 60)
    (surf : T = plane P) (hj : 0 ≤ j) (hl : 0 ≤ l) (hl' : l < 5695-2*j)
    (hw : 1 ≤ w) (hw' : w < 36) :
    let x := cell d j.toNat l.toNat
    65536 + Grid.slope T j l = (rise x:ℤ) ∧
    Link.read ρ (labels d) j l w = fees x w ∧
    (j.toNat ≤ Joint.single ρ.s w →
      (offer x w:ℤ)+M.credit w+room d x w ≤ fees x w+price ρ x w) ∧
    (∀ u : ℤ, 1 ≤ u → u ≤ 36 → Joint.admits ρ.s j l u w →
       Link.read ρ (labels d) (Mesh.ix ρ.s.params j l) (2*j+l%2) u ≤ offer x w) := by
  let i := 2847-j-l/2-l%2
  have hi : 0 ≤ i := by unfold i; omega
  have eq : i.toNat+j.toNat+(l/2).toNat+1+(l%2).toNat=2848 := by unfold i; omega
  have hb : (l%2).toNat ≤ 1 := by omega
  have tile := (every sz anc chart eq hb).1.1
  have se := slope_eq P eq hb
  have jl : 2*(l/2).toNat+(l%2).toNat = l.toNat := by omega
  have hix : Mesh.ix ρ.s.params j l = i := by
    simp only [Mesh.ix,Joint.Spec.params]; unfold i; norm_num
  rw [show (j.toNat:ℤ)=j by omega,show 2*((l/2).toNat:ℤ)+((l%2).toNat:ℤ)=l by omega] at se
  simp only [Local,jl,rates] at tile
  dsimp only
  refine ⟨by rw [surf,se,tile.1],?_,tile.2.2.2 w hw hw',?_⟩
  · have lim := (tile.2.1 w hw (by omega)).2
    unfold Link.read labels fees
    rw [Int.toNat_natCast,min_eq_right]
    unfold fees at lim
    omega
  · intro u hu hu' hf
    have act : Joint.permit ρ.s i.toNat j.toNat (l%2).toNat u.toNat w := by
      unfold Joint.permit
      have e₁ : (i.toNat:ℤ)=i := by omega
      have e₂ : (j.toNat:ℤ)=j := by omega
      have e₃ : ((l%2).toNat:ℤ)=l%2 := by omega
      have e₄ : (u.toNat:ℤ)=u := by omega
      zify
      simp only [e₁,e₂,e₃,e₄,Joint.admits,hix] at hf ⊢
      exact hf
    have src := tile.2.2.1 _ _ (by omega) (by omega) hw hw' act
    rw [hix,Link.read,show (2*j+l%2).toNat = 2*j.toNat+(l%2).toNat by omega]
    exact le_trans (min_le_right _ _) src

theorem certificate (sz : Sound (rates ρ M F)) (fit : Fits ρ M F) (anc : Anchor P)
    (chart : Chart (rates ρ M F) P d 0 60) (test : Slice (row (rates ρ M F) d) 0 2848)
    (surf : T = plane P) : Vary.Valid ρ M T (labels d) (rooms d) := by
  suffices ∀ j l u : ℤ, 0 ≤ j → 0 ≤ l → l < 5695-2*j → 1 ≤ u → u ≤ 36 →
      ∀ w : ℕ, 1 ≤ w → w < 36 → Joint.admits ρ.s j l u w →
        Vary.Cell ρ M T (labels d) (rooms d) j l u w by
    intro j l hl u hu w hw act
    exact this _ _ _ (by omega) (by omega) hl (by omega) (by omega) w hw w.isLt act
  intro j l u hj hl hl' hu hu' w hw hw' act
  obtain ⟨sl,vl,p,f⟩ := located sz anc chart surf hj hl hl' hw hw'
  have en : j.toNat ≤ Joint.single ρ.s w := by have := act.1; omega
  have src := f u hu hu' act
  specialize p en
  simp only [Vary.Cell,Reserve.extra,rooms]
  constructor
  · rw [sl,vl]
    unfold price at p
    omega
  intro a b dif hh hh' ha
  let h := l + orient (up ρ w) a.val
  let v := l + orient (up ρ w) b.val
  obtain ⟨sh,vh,_⟩ := located sz anc chart surf hj hh hh' hw hw'
  rw [sh,vh,sl]
  have direct : if ρ.s.t < w then l.toNat ≤ v.toNat ∧ v.toNat ≤ h.toNat ∧ h.toNat ≤ l.toNat+2
      else h.toNat ≤ v.toNat ∧ v.toNat ≤ l.toNat ∧ l.toNat ≤ h.toNat+2 := by
    unfold h v
    simp only [orient,up,decide_eq_true_eq] at hh ⊢
    split_ifs at * <;> omega
  have res := move sz fit (j:=j.toNat) (h:=h.toNat) (by omega) (test _ (by omega) (by omega))
    (by unfold stop;omega) (by unfold stop h;omega) hw hw' dif en direct p
  unfold price h v at res
  omega
end E612.Odd.Weave.Rated
