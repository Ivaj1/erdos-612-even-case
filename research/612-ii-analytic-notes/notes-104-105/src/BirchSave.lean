import BirchTrim
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}
variable {F : Nat → Nat} {R : Nat → Nat → Prop}

theorem covered (p : Pairs r t n v) (hr : 3≤r)
    (b : ∀ i, 0≤trim r t v a e i) (he : 0<e) (h : Slots r v a e) :
    Slots r v (trim r t v a e) e := by
  intro i _ _ u
  have c:=free p hr (i:=i) u
  have inner : ∀ j, j<3 → (v (i+1+j)).a<2*(t*(3*r-1)) := by
    intro j y
    rcases (show i+1+j=i+1 ∨ i+1+j=i+2 ∨ i+1+j=i+3 by omega) with k|k|k <;> rw [k] <;> omega
  obtain ⟨w,f,m⟩:=h i u
  by_cases z : 0<2*r-(v (i+2)).k
  · have l:=c.2.2.2 z
    have all : ∀ j, j<5 → (v (i+j)).a<2*(t*(3*r-1)) := by
      intro j y
      rcases (show i+j=i ∨ i+j=i+1 ∨ i+j=i+2 ∨ i+j=i+3 ∨ i+j=i+4 by omega)
        with k|k|k|k|k <;> rw [k] <;> omega
    refine ⟨keep b he w all,?_,fun d=>keep b he (m d) inner⟩
    intro g
    exact ⟨keep b he (f g).1 (fun j y=>all j (by omega)),
      keep b he (f g).2 (by intro j y;rw [show i+1+j=i+(j+1) by omega];exact all _ (by omega))⟩
  have s:=keep b he (m (by omega)) inner
  have :=b i;have :=b (i+4)
  simp only [total,Nat.add_assoc,Nat.reduceAdd] at s ⊢
  omega

theorem transfer (hr : 3≤r) (ht : t≤r+2) (h : Pairs r t n v)
    (he : 0<e) (p : per n a) (l : ∀ i, 0≤a i)
    (c : Slots r v a e) (d : total a 0 n<e*(r*t*n-area v n)) : Counter r t := by
  obtain ⟨p',l',m⟩:=canTrim h p l he
  exact roundWord hr ht h he p' l' (fun i=>Int.min_le_right _ _)
     (covered h hr l' he c) (by omega)

def dueAt (r : Int) (v : Nat → Pt) (i : Nat) :=
  err r (v (i+1)) (v (i+2)) (v (i+3))
def gate (r : Int) (v : Nat → Pt) (i : Nat) := 2*r-(v (i+2)).k

def mark (r : Int) (n : Nat) (v : Nat → Pt) (i j : Nat) :=
  (0<dueAt r v i ∧ (j=5 ∨ (j=4 ∧ gate r v i<dueAt r v i))) ∨
  (0<dueAt r v (i+n-1) ∧
    ((j=4 ∧ gate r v (i+n-1)<dueAt r v (i+n-1)) ∨
     (j=3 ∧ 2*gate r v (i+n-1)<dueAt r v (i+n-1))))

theorem orbit (h : Pairs r t n v) (i : Nat) :
    dueAt r v (i+n)=dueAt r v i ∧ gate r v (i+n)=gate r v i := by
  unfold dueAt gate
  rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,
    show i+n+3=i+3+n by omega,h.pv,h.pv,h.pv];exact ⟨rfl,rfl⟩

theorem repeats (h : Pairs r t n v) (i j : Nat) :
    mark r n v (i+n) j ↔ mark r n v i j := by
  have :=h.pos
  unfold mark
  rw [show i+n+n-1=i+n-1+n by omega,(orbit h i).1,(orbit h i).2,
    (orbit h (i+n-1)).1,(orbit h (i+n-1)).2]

theorem allSlots (h : Pairs r t n v)
    (f : ∀ i j, mark r n v i j → e≤total a i j) : Slots r v a e := by
  intro i
  change 0<dueAt r v i → _ ∧ (gate r v i<dueAt r v i → _ ∧ _) ∧
    (2*gate r v i<dueAt r v i → _)
  intro z
  have b (j : Nat) (x : (j=4 ∧ gate r v i<dueAt r v i) ∨ (j=3 ∧ 2*gate r v i<dueAt r v i)) :
      e≤total a (i+1) j := by
    apply f;right
    rw [show i+1+n-1=i+n by omega,(orbit h i).1,(orbit h i).2]
    exact ⟨z,x⟩
  exact ⟨f _ _ (Or.inl ⟨z,Or.inl rfl⟩),fun u=>
    ⟨f _ _ (Or.inl ⟨z,Or.inr ⟨rfl,u⟩⟩),b _ (Or.inl ⟨rfl,u⟩)⟩,fun u=>b _ (Or.inr ⟨rfl,u⟩)⟩
end E612.Birch
