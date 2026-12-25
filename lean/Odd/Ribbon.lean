import Odd.Blocks
import Layer.Words

/-! Full coloured periods with overlap. A layer is a natural number with
one lane per colour. Cutting to 12 bits is part of the decoder, so there
are no well-formedness assumptions on the code. In particular the degree
test counts a colour in both neighbours when it occurs in both. -/
namespace E612.Odd.Ribbon
open E612.Words Finset
variable {k p r t d z i c x y w : ℕ}

/-- Alternate the full classes between the two ends of the palette.
The inner class can be smaller than the others. -/
def layer (k p z i : ℕ) :=
  let j := i%p
  let a := (z >>> (24*j))%4096
  let u := (z >>> (24*j+12))%4096
  let n := (a-1)/u
  let b := a-n*u
  let x := ones n*u
  cut k 4095 (if j%2=0 then x+(b <<< (24*n))
    else ((b+(x <<< 24)) <<< (24*(k-n-1))))

def size (x : ℕ) := x%(B-1)

def safe (k d x y w : ℕ) :=
  Nat.beq (ones k*H &&& ge k y (ones k*1) &&&
    ge k (x+y+w+ones k*d) (ones k*(size x+size y+size w+1))) 0

def linked (_k x y : ℕ) (a b : ℕ) :=
  Nat.ble 1 (dig x a) && (Nat.ble 1 (dig x b) || Nat.beq (dig y a) 0)

def good (k d p z i : ℕ) :=
  let x := layer k p z i
  let y := layer k p z (i+1)
  let w := layer k p z (i+2)
  safe k d x y w && (linked k x y 0 1 || linked k x y (k-1) (k-2))

def all (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && all f n

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n + total f n

def test (r t p z : ℕ) :=
  let k := 2*r
  let d := t*(3*r-1)
  let f := layer k p z
  Nat.ble 2 r && Nat.ble k 128 && Nat.ble 1 t && Nat.ble d 4095 && Nat.ble 3 p &&
  Nat.ble 1 (dig (f 0) 2) && Nat.ble 1 (dig (f (p-1)) (k-1)) &&
  Nat.ble 1 (dig (f 1) (k-1)) &&
  Nat.ble (size (f 0)+size (f 1)+size (f 2))
    (d+(dig (f 0) (k-1)+dig (f 1) (k-1)+dig (f 2) (k-1))) &&
  all (good k d p z) p &&
  Nat.ble (total (fun i => size (f i)) p+1) (r*t*p)

theorem pack_mod (n : ℕ) (f : ℕ → ℕ) :
    pack n f % (B-1) = (∑ j ∈ range n, f j) % (B-1) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ', Nat.add_comm _ (f 0),
      Nat.add_mod, Nat.mul_mod, ih, show B%(B-1) = 1 by decide,
      one_mul, Nat.mod_mod, ← Nat.add_mod]

theorem lanes (k p z i : ℕ) :
    Has k (layer k p z i) (dig (layer k p z i)) :=
  has_cut _ _ (by decide)

theorem limit (p z i : ℕ) (hc : c < k) :
    dig (layer k p z i) c ≤ 4095 :=
  cut_le _ (by decide) hc

theorem sum_layer (hk : k ≤ 128) (p z i : ℕ) :
    (∑ c ∈ range k, dig (layer k p z i) c) = size (layer k p z i) := by
  have hh := sum_le_sum (s:=range k) (fun j h => limit p z i (mem_range.mp h))
  rw [sum_const,card_range,smul_eq_mul] at hh
  have h := pack_mod k (dig (layer k p z i))
  rw [show pack k _ = _ from lanes k p z i,
    Nat.mod_eq_of_lt (show (∑ c ∈ range k, dig (layer k p z i) c) < B-1 by unfold B; omega)] at h
  exact h.symm

theorem small (hk : k ≤ 128) (p z i : ℕ) : size (layer k p z i) ≤ 524160 := by
  rw [← sum_layer hk]
  have hh := sum_le_sum (s:=range k) (fun j h => limit p z i (mem_range.mp h))
  rw [sum_const,card_range,smul_eq_mul] at hh
  omega

theorem degree (hk : k ≤ 128) (hd : d ≤ 4095) (hc : c < k)
    (ok : safe k d (layer k p z i) (layer k p z (i+1)) (layer k p z (i+2)) = true)
    (pos : 0 < dig (layer k p z (i+1)) c) :
    d + (dig (layer k p z i) c + dig (layer k p z (i+1)) c + dig (layer k p z (i+2)) c) ≤
      size (layer k p z i)+size (layer k p z (i+1))+size (layer k p z (i+2)) := by
  rw [safe, Nat.beq_eq] at ok
  have bad := clear (by rw [← Nat.and_assoc]; exact ok :
    ones k*H &&& (ge k (layer k p z (i+1)) (ones k*1) &&&
      ge k (layer k p z i+layer k p z (i+1)+layer k p z (i+2)+ones k*d)
        (ones k*(size (layer k p z i)+size (layer k p z (i+1))+size (layer k p z (i+2))+1))) = 0) hc
  rw [flag_and,flag_ge (lanes ..) (Has.const _ _)
    (by intro j hj; have := limit p z (i+1) hj; unfold H; omega) (by intros; decide) hc,
    flag_ge ((((lanes ..).add (lanes ..)).add (lanes ..)).add (Has.const _ _)) (Has.const _ _)
      (by intro j hj; have := limit p z i hj; have := limit p z (i+1) hj
          have := limit p z (i+2) hj; unfold H; omega)
      (by intro j hj; have := small hk p z i; have := small hk p z (i+1)
          have := small hk p z (i+2); unfold H; omega) hc] at bad
  omega

theorem link {a b : ℕ} (ha : a < k) (hb : b < k) (hne : a ≠ b)
    (h : linked k x y a b = true) (hpos : 0 < dig y c) :
    ∃ j < k, j ≠ c ∧ 0 < dig x j := by
  simp only [linked, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  by_cases e : a = c
  · subst c
    exact ⟨b,hb,Ne.symm hne,by omega⟩
  exact ⟨a,ha,e,h.1⟩

theorem good_at {f : ℕ → Bool} (a : all f p = true) (hi : i < p) : f i = true := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [all,Bool.and_eq_true] at a
    by_cases h : i=p
    · exact h.symm ▸ a.1
    exact ih a.2 (by omega)

theorem sum_total (f : ℕ → ℕ) (p : ℕ) : total f p = ∑ i ∈ range p, f i := by
  induction p with
  | zero => simp [total]
  | succ p ih => rw [total,ih,sum_range_succ,Nat.add_comm]

/-- Decode to the finite tables used in the graph construction. -/
def table (k p z : ℕ) : Block :=
  List.ofFn fun i : Fin p => List.ofFn fun c : Fin k => dig (layer k p z i.val) c.val

theorem read (hp : 0 < p) (hc : c < k) (z i : ℕ) :
    ent p (table k p z) i c = dig (layer k p z i) c := by
  have h := Nat.mod_lt i hp
  simp [table,ent,List.getD_eq_getElem?_getD,h,hc,layer]

theorem weight (hk : k ≤ 128) (hp : 0 < p) (z i : ℕ) :
    lsz k (ent p (table k p z)) i = size (layer k p z i) := by
  rw [← sum_layer hk]
  exact sum_congr rfl fun _ h => read hp (mem_range.mp h) z i

set_option maxHeartbeats 2500000 in
theorem sound (h : test r t p z = true) : ¬Claim r (t*(3*r-1)) := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr,hk⟩,ht⟩,hd⟩,hp⟩,h₂⟩,hl⟩,h₁⟩,tight⟩,valid⟩,loss⟩ := h
  have hp' : 0 < p := by omega
  have hm : 2*r-1 < 2*r := by omega
  have read' := fun {c : ℕ} (hc : c < 2*r) => read hp' hc z
  have size' := weight hk hp' z
  apply colored (p:=p) (j:=0) (c:=2*r-1) (T:=table (2*r) p z) hr ht
  · refine ⟨?_,?_,⟨2,by omega,by omega,by omega,?_⟩,
      ⟨_,hm,by omega,?_⟩,⟨_,hm,by omega,?_⟩,by omega,hm,?_,?_⟩
    · intro i hi c hc hpos
      have a := good_at valid hi
      simp only [good,Bool.and_eq_true] at a
      rw [read' hc] at hpos
      simp only [read' hc,size']
      exact degree hk hd hc a.1 hpos
    · intro i hi c hc hpos
      have a := good_at valid hi
      simp only [good,Bool.and_eq_true,Bool.or_eq_true] at a
      rw [read' hc] at hpos
      obtain ⟨j,hj,hne,e⟩ : ∃ j < 2*r, j ≠ c ∧ 0 < dig (layer (2*r) p z i) j := by
        rcases a.2 with h|h
        · exact link (by omega) (by omega) (by omega) h hpos
        · exact link hm (by omega) (by omega) h hpos
      exact ⟨j,hj,hne,(read' hj _).symm ▸ e⟩
    · rw [read' (by omega)]; exact h₂
    · rw [read' hm]; exact hl
    · rw [read' hm]; exact hl
    · rw [read' hm]; exact h₁
    · simp only [size',read' hm]; exact tight
  · rw [sum_total] at loss
    unfold mass
    simp only [size']
    exact loss

end E612.Odd.Ribbon
