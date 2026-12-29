import ShoalList
namespace E612.Shoal
open Bridge Hill Bank Shore
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

def mode (a b t : Series) (i : Nat) : Move :=
  ⟨b i+t i-b (i+1),t i,a (i+1)+t i-a i⟩

noncomputable def mark (r : Int) (a b : Series) (i : Nat) :=
  level r (a i) (b (i+1))

def band (a b t : Series) (i j : Nat) :=
  ∀ k, i≤k → k≤j → (mode a b t k).light

theorem angles (s : Normal r n a b t) (g : i+1<n)
    (f : 14≤t i) (h : 14≤t (i+1)) (k1 : (mode a b t i).fee≤1) :
    (mode a b t i).light := by
  have :=(s.line.go i (by omega)).hw
  have :=(s.high i g f h).2.2.1
  exact ⟨by unfold mode;simp;omega,by unfold mode;simp;omega,f,k1⟩

theorem inc (l : (mode a b t k).light) :
    a (k+1)<a k ∧ b k<b (k+1) := by
  have h:=Move.angles l
  simp only [Move.dx,Move.dy,mode] at h;omega

theorem order (g : band a b t i j) (e : i≤j) :
    a j≤a i ∧ b i≤b j := by
  induction j with
  | zero => have : i=0 := by omega
            subst i;omega
  | succ j ih =>
    by_cases v : i=j+1
    · subst i;omega
    have := ih (fun k h u => g k h (by omega)) (by omega)
    have :=inc (g j (by omega) (by omega));omega

theorem movement (s : Trail r n a b t) (g : band a b t i j) (e : i≤j) (m : j<n) :
    a j≤a i ∧ b (i+1)≤b (j+1) ∧ mark r a b i≤mark r a b j := by
  have f := s.go i (by omega)
  have q:=(order g e).1
  have v : b (i+1)≤b (j+1) := by
    by_cases h : i=j
    · rw [h];omega
    have :=order (i:=i+1) (j:=j) (a:=a) (b:=b) (t:=t)
        (fun k l r => g k (by omega) r) (by omega)
    have := inc (g j e (by omega));omega
  exact ⟨q,v,(moving f.hr (s.go j m).hx f.hz q v).1⟩

variable {l : Nat}
theorem ride (hr : 16≤r) (s : Trail r n a b t) (g : band a b t i j)
    (x0 : i<l) (x1 : l<j) (m : j<n) (v : mark r a b i=mark r a b j) :
    (mode a b t l).test r (a (i+1)) (b (i+1)) (a j) (b j) := by
  have f:=s.go l (by omega)
  have o:=s.go i (by omega);have u:=s.go j m
  have b0:=g l (by omega) (by omega)
  have b1:=Move.angles b0
  obtain ⟨h1,h2,h3⟩:=movement (i:=i) (j:=l) s (fun k h e=>g k h (by omega)) (by omega) (by omega)
  obtain ⟨g1,g2,g3⟩:=movement (i:=l) (j:=j) s (fun k h e=>g k (by omega) e) (by omega) m
  have e:=(moving hr f.hx o.hz h1 h2).2 (show mark r a b i=mark r a b l by omega)
  have d:=(moving hr u.hx f.hz g1 g2).2 (show mark r a b l=mark r a b j by omega)
  have a0:=(e.1 _ _ b1.2.2.2.2.1 (own f))
  have b3:=(d.2 _ _ b1.2.2.2.2.2 (own (invert f)))
  have v1:=inc (g i (by omega) (by omega))
  have v2:=inc (g j (by omega) (by omega))
  have z:=(s.on (i+1) (by omega));have y:=(s.on j (by omega))
  have h:=enough hr b1.2.2.1
  exact ⟨b0,better h o.hx (by omega) (by omega) o.hz o.hz (Int.le_refl _) (by omega) a0,
    better h u.hz y.1 (by omega) u.hx u.hx (Int.le_refl _) (by omega) b3⟩
end E612.Shoal
