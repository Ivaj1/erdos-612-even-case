import RillSum
namespace E612.Rill
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Ness

structure Claim where
  src : Box
  loss : Int
  lead : Int
deriving Repr, DecidableEq

def Box.contains (d t : Box) : Bool :=
  d.l≤t.l && t.h≤d.h && d.L≤t.L && t.H≤d.H

theorem Box.map {d t : Box} (f : 0≤u) (g : 0≤v)
    (a : d.contains t=true) (h : t.covers u v n j) : d.covers u v n j := by
  simp [contains] at a
  obtain ⟨⟨⟨a1,a2⟩,a3⟩,a4⟩:=a
  have :=Int.mul_le_mul_of_nonneg_right a1 f
  have :=Int.mul_le_mul_of_nonneg_right a2 f
  have :=Int.mul_le_mul_of_nonneg_right a3 g
  have :=Int.mul_le_mul_of_nonneg_right a4 g
  unfold covers left right at *;omega

def covers (d : Box) (ts : List Tile) :=
  total (fun t=>if t.src.contains d then t.amt else 0) ts

theorem mono (d : Box) (m : Mix r b A B u v n) (w : d.covers u v n j)
    (ts : List Tile) (h : OK ts) : covers d ts≤active u v n j ts := by
  unfold covers active
  induction ts with
  | nil => exact Int.le_refl _
  | cons t ts ih =>
    have :=ih (fun t a=>h _ (List.mem_cons_of_mem _ a))
    have z:=h t (by simp)
    have h0 : (if t.src.contains d then t.amt else 0)≤t.rate u v n j := by
      unfold Tile.rate
      split
      next c => rw [ite_eq_left (Box.map m.first m.last c w)];omega
      split <;>omega
    simp only [total];omega

theorem positive (ts : List Tile) (h : OK ts) :
    0≤active u v n j ts := by
  unfold active
  induction ts with
  | nil => exact Int.le_refl _
  | cons t ts ih =>
    have :=ih (fun t a=>h _ (List.mem_cons_of_mem _ a))
    have z:=h t (by simp)
    have g : 0≤t.rate u v n j := by unfold Tile.rate;split <;>omega
    simp only [total];omega

def Cover.meets (C : Cover) (k : Int) (t : Claim) : Bool :=
  max t.lead (t.loss-k) ≤ C.base+covers t.src C.tiles

def Proper (r b θ u v n B : Int) (req : List Claim) : Prop :=
  (∀ j, 0≤j → j<8500*r → r<b → 5251*r≤j →
     ∃ t∈req, t.src.covers u v n j ∧ -1000≤t.lead) ∧
  (∀ j, 0≤j → j<8500*r → bend r b j →
     ∃ t∈req, t.src.covers u v n j ∧ 0≤t.lead) ∧
  (∀ k j y p q w, 0<k → Fit (k*r) (k*b) (k*j) y p q w →
     Pay θ (raster B) 0 p q w ∨
     ∃ t∈req, t.src.covers u v n j ∧ Pay θ (-t.lead) t.loss p q w)

structure Guard (C : Cover) (req : List Claim) (c k A B θ : Int) : Prop where
  paid : Paid C c A B θ
  base : -(raster B)≤C.base ∧ 0≤C.base+k
  safe : req.all (C.meets k)=true

theorem protect (C : Cover) {req : List Claim} (g : Guard C req c k A B θ)
    (m : Mix r b A B u v n) (t : Claim) (e : t∈req) (h : t.src.covers u v n j) :
    t.lead≤C.slope u v n j ∧ t.loss≤C.slope u v n j+k := by
  have a:=List.all_eq_true.mp g.safe t e
  have :=mono t.src m h _ g.paid.1
  simp [Cover.meets] at a;unfold Cover.slope;omega

theorem bottom (C : Cover) {req : List Claim} (g : Guard C req c k A B θ) :
    -(raster B)≤C.slope u v n j ∧ 0≤C.slope u v n j+k := by
  have :=positive (u:=u) (v:=v) (n:=n) (j:=j) _ g.paid.1
  have :=g.base;unfold Cover.slope;omega

theorem payUp (a : 0≤2*q-p-w) (d : Pay θ f g p q w) (i : l≤f) (e : g≤h) :
    Pay θ l h p q w := by
  have :=Int.mul_le_mul_of_nonneg_right i a
  have :=Int.mul_le_mul_of_nonneg_right e a
  unfold Pay at *;omega

end E612.Rill
