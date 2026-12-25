import Odd.HalfBound

/-! Keep the validated interior potential and use it with different
geometry. Only a single boundary row needs an additional check. -/
namespace E612.Odd.Mesh.Half
variable {p : Params} {r h : ℕ} {T : Data p}

def changeAt (p : Params) (r h : ℕ) : Params := {p with rank:=r, h:=h}
def reuse (T : Data p) (r h : ℕ) : Data (changeAt p r h) := ⟨T.vertices,T.labels,T.cuts⟩

theorem restrict {a b z : ℤ} (pos : 0 < h)
    (ratio : p.rank*h ≤ r*p.h) (test : allowed (changeAt p r h) a b z) :
    allowed p a b z := by
  by_cases e : 3*(p.t:ℤ)*a ≤ 2*p.n*b
  · exact .inl e
  right
  have te := test.resolve_left e
  simp only [changeAt] at te
  zify at ratio pos
  have diff := mul_nonneg (sub_nonneg.mpr ratio) (sub_nonneg.mpr (not_le.mp e).le)
  apply le_of_mul_le_mul_left _ pos
  linarith only [diff,mul_le_mul_of_nonneg_left te (Int.natCast_nonneg p.h)]

theorem reuse_sound (orig : p.Regular) (ok : Sound T) (pos : 0 < h)
    (ratio : p.rank*h ≤ r*p.h) : Sound (reuse T r h) := by
  refine ⟨ok.grid,?_⟩
  intro j l u w b f _ hj hj' hl hl' hu hu' hw hw' hf ho ho' he
  have back : feasible p j l u w :=
    ⟨restrict pos ratio hf.1,hf.2.imp_right (restrict pos ratio)⟩
  exact ok.transfer orig hj hj' hl hl' hu hu' hw hw' back ho ho' he

theorem earlier (ok : Fast.Checked T) (orig : Ready p) (fits : Fast.Fits p)
    (geo : Geometry (changeAt p r h)) (wide : Far (reuse T r h)) (pos : 0 < h) (ratio : p.rank*h ≤ r*p.h)
    {s : ℕ} (hr : r ≤ s) (trim : border (reuse T r h)) :
    Claim s (p.t*(3*s-1)) :=
  from_sound (p:=changeAt p r h) (T:=reuse T r h) (reuse_sound (h:=h) (r:=r) orig.1.1 (Fast.sound ok fits (by have := orig.1.2.1;omega))
    pos ratio) trim wide geo hr

end E612.Odd.Mesh.Half
