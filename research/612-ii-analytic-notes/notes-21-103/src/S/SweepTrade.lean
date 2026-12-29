import SweepBox
namespace E612.Corridor
open Contacts
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {r t p q w L x y z R P W i j k n C d a b u v A B : Int}

variable {l m s : List Tile} {h g : Tile}

theorem divide (d : Walk r t x L (l++m)) :
    Walk r t x L l ∧ Walk r t (x-dx l) (L+dz l) m := by
  induction l generalizing x L with
  | nil => exact ⟨trivial,by simpa [dx,dz] using d⟩
  | cons h l ih =>
    have e := ih (x:=x-h.dx) (L:=L+h.dz) d.2.2.2
    refine ⟨⟨d.1,d.2.1,d.2.2.1,e.1⟩,?_⟩
    simp only [dx,dz,List.map_cons,List.sum_cons,subsub,←Int.add_assoc] at e ⊢
    exact e.2

theorem march (d : Walk r t x L l) (b : h ∈ l) :
    h.mon ∧ h.start r t (x-dx l) (L+dz l) ∧ h.stop r t x L := by
  induction l generalizing x L with
  | nil => simp at b
  | cons g l ih =>
    have u := d.1
    have v := d.2.2.2
    have z : ∀ j ∈ l, Tile.mon j := by
      intro j a
      obtain ⟨s,m,e⟩ := List.append_of_mem a
      rw [e] at v
      exact (exposed v).1
    have n := nonneg z
    have j : dx (g::l)=g.dx+dx l := by simp [dx]
    have k : dz (g::l)=g.dz+dz l := by simp [dz]
    unfold Tile.mon at u
    rcases List.mem_cons.mp b with b|b
    · subst h
      exact ⟨u,move d.2.1 (by omega) (by omega),move d.2.2.1 (by omega) (by omega)⟩
    have w := ih v b
    exact ⟨w.1,move w.2.1 (by omega) (by omega),move w.2.2 (by omega) (by omega)⟩

theorem trading (d : Walk r t x L (l++m++s))
    (e : ∀ h ∈ m, h ∈ l ∧ h ∈ s) :
    ∀ h ∈ m, Box r t (x-dx l) (L+dz l) (x-dx l-dx m) (L+dz l+dz m) h := by
  intro h hm
  have a := divide d
  have b := march (divide a.1).1 (e h hm).1
  have c := march a.2 (e h hm).2
  rw [splitX,splitZ,subsub,←Int.add_assoc] at c
  exact ⟨b.1,b.2.1,c.2.2⟩

theorem surgery {m' : List Tile} (d : Walk r t x L (l++m++s))
    (e : ∀ h ∈ m, h ∈ l ∧ h ∈ s) (inc : ∀ h ∈ m', h ∈ m)
    (u : dx m'=dx m) (v : dz m'=dz m) (b : fee t m'≤fee t m) :
    Walk r t x L (l++m'++s) ∧ dx (l++m'++s)=dx (l++m++s) ∧
    dz (l++m'++s)=dz (l++m++s) ∧ fee t (l++m'++s)≤fee t (l++m++s) := by
  have a := divide d
  have w := (divide a.1).1
  refine ⟨fuse (fuse w (rectangle ?_)) ?_,?_,?_,?_⟩
  · rw [u,v];exact fun h k => trading d e h (inc h k)
  · rw [splitX,splitZ,u,v,←splitX,←splitZ];exact a.2
  · simp only [splitX,u]
  · simp only [splitZ,v]
  simp only [splitFee];omega

-- One adjacent exchange in a fixed central excess.
theorem exchange (d : Walk r t x L [g,h]) (q0 : g.q=h.q)
    (e : g.p≤h.p) (v : h.w≤g.w) : Walk r t x L [h,g] := by
  have a := d.1;have b := d.2.2.2.1
  have l := d.2.1
  have f := d.2.2.2.2.2.1
  unfold Tile.start at l
  unfold Tile.stop at f
  unfold Tile.mon at a b
  have l0 : h.start r t x L := by
    unfold Tile.start
    exact ease l (by omega) (by omega) e (by omega) (by rw [q0];omega)
  have f0 : g.stop r t (x-h.dx-g.dx) (L+h.dz+g.dz) := by
    unfold Tile.stop
    exact ease f (by omega) (by omega) v (by omega) (by rw [q0];omega)
  exact ⟨b,l0,move f (by omega) (by omega),a,move l (by omega) (by omega),f0,trivial⟩

end E612.Corridor
