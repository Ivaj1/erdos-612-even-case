import CoveBand
namespace E612.Cove
open Bridge Hill Bank Shore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

variable {l h : Nat}
theorem cheapest (hr : 16≤r) (s : Jetty.Core r n a b t)
    (g : band a b t i j) (x0 : i<l) (x1 : l<j) (m : j<n)
    {e : Move} (eq : (mode a b t l).q=e.q) (u : e.test r (a (i+1)) (b (i+1)) (a j) (b j)) :
    (2≤b l → (mode a b t l).p≤e.p) ∧ (mode a b t l).w≤e.w := by
  have w:=s.line.go l (by omega)
  have t0 : 14≤t (l-1) := (Move.angles (g (l-1) (by omega) (by omega))).2.2.1
  have t1 : 14≤t l := (Move.angles (g l (by omega) (by omega))).2.2.1
  have t2 : 14≤t (l+1) := (Move.angles (g (l+1) (by omega) (by omega))).2.2.1
  have d : t l=e.q :=eq
  have v:=inc (g (l-1) (by omega) (by omega))
  rw [show l-1+1=l by omega] at v
  have v0:=(s.line.on (l-1) (by omega)).1
  have v1:=Jetty.strict hr s (by omega : l+1≤n)
  have o1:=order (a:=a) (b:=b) (t:=t) (i:=i+1) (j:=l)
    (fun k u h=>g k (by omega) (by omega)) (by omega)
  have o2:=order (a:=a) (b:=b) (t:=t) (i:=l+1) (j:=j)
    (fun k u h=>g k (by omega) (by omega)) (by omega)
  have vi:=inc (g l (by omega) (by omega))
  have h1:=(s.line.on (i+1) (by omega))
  have h2:=(s.line.on j (by omega))
  have vc:=enough hr t1
  obtain ⟨_,lp,rp⟩:=u
  rw [←d] at lp rp
  have lb : ∀ B, 1≤B → fit r (t l) (a l) (b (l+1)) (B+t l-b (l+1)) → b l≤B := by
    intro B f r
    have tl:=tightB s.line s.bottom (k:=l-1) (B:=B) (by omega) t0
    rw [show l-1+1=l by omega,show l-1+2=l+1 by omega] at tl
    exact tl t1 f r
  let Z:= max 1 (b (l+1)-t l+e.p)
  have f := lb Z (by unfold Z;omega)
    (better vc (by omega) w.hx (by omega) h1.1 w.hz (by unfold Z;omega) (by unfold Z;omega) lp)
  let X := max (b (l+1)) (a l-t l+e.w)
  have x:=tightA s.line s.bottom (by omega) t1 t2 (by unfold X;omega : b (l+1)≤X)
    (better vc h2.1 w.hz (by omega) (by omega) w.hx (by unfold X;omega) (by unfold X;omega) rp)
  unfold X at x;unfold Z at f
  simp only [mode];omega

theorem unique (hr : 16≤r) (s : Jetty.Core r n a b t)
    (g : band a b t i j) (m : j<n) (v : mark r a b i=mark r a b j)
    (l1 : i<l) (l2 : l<j) (h1 : i<h) (h2 : h<j) (q : t l=t h) :
    mode a b t l=mode a b t h := by
  have f:=cheapest (e:=mode a b t h) hr s g l1 l2 m q (ride hr s.line g h1 h2 m v)
  have k:=cheapest (e:=mode a b t l) hr s g h1 h2 m q.symm (ride hr s.line g l1 l2 m v)
  have y1 : b (i+1)≤b l ∧ b l≤b (l+1) ∧ b (l+1)≤b (j+1) := by
    have vl:=movement (i:=i) (j:=l-1) s.line (fun k u c =>g k u (by omega)) (by omega) (by omega)
    rw [show l-1+1=l by omega] at vl
    exact ⟨vl.2.1,(inc (g l (by omega) (by omega))).2,
       (movement (i:=l) (j:=j) s.line (fun k u c =>g k (by omega) c) (by omega) m).2.1⟩
  have y2 : b (i+1)≤b h ∧ b h≤b (h+1) ∧ b (h+1)≤b (j+1) := by
    have vl:=movement (i:=i) (j:=h-1) s.line (fun k u c =>g k u (by omega)) (by omega) (by omega)
    rw [show h-1+1=h by omega] at vl
    exact ⟨vl.2.1,(inc (g h (by omega) (by omega))).2,
       (movement (i:=h) (j:=j) s.line (fun k u c =>g k (by omega) c) (by omega) m).2.1⟩
  have := (s.line.on (i+1) (by omega)).1
  have m0:=movement s.line g (by omega) m
  have := (moving hr (s.line.go j m).hx (s.line.go i (by omega)).hz m0.1 m0.2.1).2 v |>.2.2
  simp only [mode] at f k ⊢
  simp only [Move.mk.injEq];omega
end E612.Cove
