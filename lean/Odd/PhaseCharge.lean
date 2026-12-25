import Odd.Transfer
import Odd.Necessary

/-! In a failed period each of the three phases must visit a low
width, including the phase containing an exterior peak. -/
namespace E612.Odd.Discharge
open Scalar Finset

variable {r t n d s : ℕ} {a u : ℕ → ℕ}

theorem phase (b : Band r t d) (h : Word (2*r) d (3*s) a u) (i : ℕ) :
    125*(r*t*(3*s)) + count (peak d) a i s ≤
    125*(∑ j ∈ range (3*s), a j) + 125*(t-1)*count (low r t) a i s := by
  have e := segment b h i s
  rw [rotate_total u h.pu,show i+3*s+1=i+1+3*s by omega,h.pa (i+1),h.pa i] at e
  have x := h.total
  have y := congrArg (· * s) b.total
  linarith only [e,x,y]

theorem stable (b : Band r t d) (h : Word (2*r) d (3*s) a u) (i : ℕ)
    (all : ∀ j < s, 5*r*t ≤ 5*a (i+3*j+2)+r) :
    125*(r*t*(3*s)) + count (peak d) a i s ≤ 125*(∑ j ∈ range (3*s), a j) := by
  have no : count (low r t) a i s = 0 := sum_eq_zero fun j hj =>
    ite_eq_right (not_lt.mpr (all j (mem_range.mp hj)))
  simpa only [no,mul_zero,add_zero] using phase b h i

theorem drop (b : Band r t d) (h : Word (2*r) d (3*s) a u) (bad : failed r t (3*s) a)
    (i : ℕ) : ∃ j < s, 5*a (i+2+3*j)+r < 5*r*t := by
  by_contra! no
  have e := stable b h i fun j hj => by rw [show i+3*j+2=i+2+3*j by omega]; exact no j hj
  unfold failed at bad
  omega

theorem distance (b : Band r t d) (h : Word (2*r) d (3*s) a u) (bad : failed r t (3*s) a) :
    5*(r*t)+2*r+37 ≤ 5*t+10*(s*(t-1)) := by
  have hr : 2 ≤ r := le_trans (by decide) b.rank
  obtain ⟨B,eq,small⟩ := h.budget hr b.degree bad
  obtain ⟨i,_,light,_⟩ := h.light hr b.degree bad
  obtain ⟨j,hj,low⟩ := drop b h bad i
  have e := h.eq i
  have := h.full (i+1)
  have := h.reach eq (i+2) j hj
  have deg := b.total
  rw [mul_assoc] at low deg
  rw [Nat.mul_sub,mul_one]
  omega

theorem other (b : Band r t d) (h : Word (2*r) d n a u) (bad : failed r t n a)
    (hn : n%3 ≠ 0) : 3*(r*t)+17 ≤ t+4*(n*(t-1)) := by
  have hr : 2 ≤ r := le_trans (by decide) b.rank
  obtain ⟨B,eq,small⟩ := h.triple.budget hr b.degree (bad.triple h.pa)
  obtain ⟨i,_,light,_⟩ := h.light hr b.degree bad
  have lo (v : ℕ) : a (i+2)-B ≤ a v := by
    let k := if n%3=1 then 2*(n/3)+1 else n/3+1
    have kk : ∃ d', 3*k = 1+d'*n := by
      unfold k
      split
      · exact ⟨2,by omega⟩
      · exact ⟨1,by omega⟩
    obtain ⟨c,hc⟩ := kk
    let j := (k*(v+(i+2)*(n-1)))%n
    have pos := h.pos
    have drop := h.triple.reach eq (i+2) j (Nat.mod_lt _ pos)
    have m : (i+2+3*j)%n = v%n := by
      unfold j
      rw [Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod,← mul_assoc 3,hc,add_mul,one_mul,mul_right_comm c n,
        ← add_assoc,Nat.add_mul_mod_self_right,add_comm v,← add_assoc,add_comm (i+2) ((i+2)*_),← Nat.mul_succ,
        Nat.succ_eq_add_one,Nat.sub_add_cancel pos,add_comm _ v,Nat.add_mul_mod_self_right]
    rw [← periodic_mod h.pa (i+2+3*j),m,periodic_mod h.pa] at drop
    exact drop
  have e := h.eq i
  have := h.full (i+1)
  have := lo i
  have := lo (i+1)
  have deg := b.total
  rw [mul_assoc] at deg
  rw [Nat.mul_sub,mul_one]
  omega

end E612.Odd.Discharge
