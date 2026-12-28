import Std
/-! The following section reuses the side tests and six published corner
bounds from NineArc.lean (Ivaj, first analytical note, ed495d04448cb62d0e5d95a28d214faa7f27920d).
Only the closing argument after 'action' is new. -/
/-!
Erdős 612(ii). A short arc at t=10 and the gap at rank 12.
The argument uses only the occupied last class on each side.
-/
namespace NineArc
set_option maxHeartbeats 3200000
abbrev Point := Nat × Nat
abbrev Front := List Point

def side (q x L z : Nat) : Prop :=
  z < L+q ∧ x ≤ 24*(L+q-z) ∧ (z-L)*((x-1)/(L+q-z)) ≤ 23*q-350+L

instance (q x L z : Nat) : Decidable (side q x L z) := by
  unfold side; infer_instance

/-- This drops the nonnegative demand from the outside neighbor. -/
def necessary (x y p q : Nat) : Prop :=
  let m := (x-1)/p+1
  m ≤ 24 ∧ x + (y-(24-m)*q) ≤ m*p

theorem side_of_contact {x L y z p q : Nat} (hp : 0 < p)
    (ht : x+y+z=350+q) (he : L+q=z+p) (h : necessary x y p q) :
    side q x L z := by
  let m := (x-1)/p+1
  change m ≤ 24 ∧ x + (y-(24-m)*q) ≤ m*p at h
  have ep : L+q-z=p := by omega
  have h₁ := Nat.mul_le_mul_right p h.1
  have h₂ : (24-m)*q+m*q=24*q := by
    rw [← Nat.add_mul, show 24-m+m=24 by omega]
  unfold side
  rw [ep]
  refine ⟨by omega,by omega,?_⟩
  by_cases c : z ≤ L
  · rw [Nat.sub_eq_zero_of_le c,Nat.zero_mul]; omega
  have a : q=p+(z-L) := by omega
  have hh : m*q=m*p+(z-L)*((x-1)/p)+(z-L) := by
    conv => lhs; rhs; rw [a]
    unfold m
    grind
  omega

private theorem mono {q x L z X M Z : Nat} (h : side q x L z)
    (hx : X ≤ x) (hl : L ≤ M) (hz : Z ≤ z) : side q X M Z := by
  unfold side at *
  obtain ⟨a,b,c⟩ := h
  have hp : L+q-z ≤ M+q-Z := by omega
  have h₁ := Nat.div_le_div_right (c:=M+q-Z) (show X-1 ≤ x-1 by omega)
  have h₂ : (x-1)/(M+q-Z) ≤ (x-1)/(L+q-z) := Nat.div_le_div_left hp (by omega)
  have h₃ := Nat.mul_le_mul (show Z-M ≤ z-L by omega) (Nat.le_trans h₁ h₂)
  omega

def step (q : Nat) (a b : Point) : Prop :=
  0 < b.1 ∧ 0 < b.2 ∧ side q a.1 a.2 b.2 ∧ side q b.2 b.1 a.1

def major (p a : Point) := p.1 ≤ a.1 ∧ a.2 ≤ p.2
def covered (ps : Front) (a : Point) := ∃ p ∈ ps, major p a

/-- Each row excludes the remaining uncovered corner at its left end. -/
def corners (q : Nat) (p : Point) (z : Nat) : Front → Bool
  | [] => !decide (side q p.1 p.2 z)
  | b::bs =>
    (!decide (side q p.1 p.2 z) || b.1 == 1 ||
      !decide (side q z (b.1-1) p.1)) && corners q p (b.2+1) bs

def check (q : Nat) (ps bs : Front) := ps.all (fun p => corners q p 1 bs)

private theorem push_one {q : Nat} {a b p : Point} {bs : Front} (s : step q a b)
    (m : major p a) {z : Nat} (hz : z ≤ b.2) (ok : corners q p z bs = true) :
    covered bs b := by
  obtain ⟨r,l,u,v⟩ := s
  obtain ⟨x,y⟩ := m
  induction bs generalizing z with
  | nil =>
    have := mono u x y hz
    simp [corners,this] at ok
  | cons c cs ih =>
    simp only [corners,Bool.and_eq_true] at ok
    by_cases h : b.2 ≤ c.2
    · refine ⟨c,by simp,?_,h⟩
      by_cases good : c.1 ≤ b.1
      · exact good
      have u' := mono u x y hz
      have v' := mono v hz (show b.1 ≤ c.1-1 by omega) x
      have ne : c.1 ≠ 1 := by omega
      simp [u',v',ne] at ok
    obtain ⟨p',mem,maj⟩ := ih (by omega : c.2+1 ≤ b.2) ok.2
    exact ⟨p', List.mem_cons_of_mem _ mem, maj⟩

private theorem push {q : Nat} {a b : Point} {ps bs : Front} (s : step q a b)
    (m : covered ps a) (ok : check q ps bs = true) :
    covered bs b := by
  obtain ⟨p,mem,maj⟩ := m
  exact push_one s maj s.2.1 (List.all_eq_true.mp ok p mem)


def Half (x : Nat) (d : Point) :=
  ∃ a b c, step 16 (x,5) a ∧ step 17 a b ∧ step 17 b c ∧ step 18 c d

def Arc (x f : Nat) :=
  0 < x ∧ 0 < f ∧ ∃ a b, Half x a ∧ Half f b ∧
  side 17 a.1 a.2 b.1 ∧ side 17 b.1 b.2 a.1

structure Plan where
  a : Front
  b : Front
  c : Front
  d : Front

def valid (x : Nat) (P : Plan) :=
  check 16 [(x,5)] P.a && check 17 P.a P.b &&
  check 17 P.b P.c && check 18 P.c P.d

private theorem run {x i : Nat} {d : Point} {P : Plan}
    (h : Half x d) (lo : i ≤ x) (v : valid i P = true) : covered P.d d := by
  obtain ⟨a,b,c,h₁,h₂,h₃,h₄⟩ := h
  simp only [valid,Bool.and_eq_true] at v
  have start : covered [(i,5)] (x,5) := ⟨(i,5),by simp,lo,Nat.le_refl 5⟩
  exact push h₄ (push h₃ (push h₂ (push h₁ start v.1.1.1) v.1.1.2) v.1.2) v.2

def apart (A B : Front) :=
  A.all (fun a => B.all (fun b =>
    !(decide (side 17 a.1 a.2 b.1) && decide (side 17 b.1 b.2 a.1))))

private theorem exclude {x f i j : Nat} (P Q : Plan)
    (h : Arc x f) (a : i ≤ x) (b : j ≤ f)
    (ok : valid i P && valid j Q && apart P.d Q.d = true) : False := by
  obtain ⟨_,_,u,v,hu,hv,cu,cv⟩ := h
  simp only [Bool.and_eq_true] at ok
  obtain ⟨p,hp,xp,yp⟩ := run hu a ok.1.1
  obtain ⟨q,hq,xq,yq⟩ := run hv b ok.1.2
  have bad := List.all_eq_true.mp (List.all_eq_true.mp ok.2 p hp) q hq
  have c := mono cu xp yp xq
  have d := mono cv xq yq xp
  simp [c,d] at bad

private theorem box1 {x f : Nat} (h : Arc x f) (a : 101 ≤ x) (b : 98 ≤ f) : False :=
  exclude ⟨[(86,7),(87,8)],
    [(70,7),(71,13),(72,14)],
    [(54,14),(57,20),(58,21)],
    [(37,25),(43,30),(44,31)]⟩
  ⟨[(83,7),(84,8)],
    [(67,7),(68,13),(69,14)],
    [(51,14),(54,20),(55,21)],
    [(34,25),(40,31),(41,32)]⟩
  h a b (by decide)

private theorem box2 {x f : Nat} (h : Arc x f) (a : 104 ≤ x) (b : 93 ≤ f) : False :=
  exclude ⟨[(89,8)],
    [(73,8),(74,14)],
    [(57,14),(59,15),(60,21)],
    [(40,24),(45,25),(46,31)]⟩
  ⟨[(78,7),(79,8)],
    [(62,7),(63,13),(64,15)],
    [(46,15),(49,21),(51,23)],
    [(29,26),(35,32),(38,34)]⟩
  h a b (by decide)

private theorem box3 {x f : Nat} (h : Arc x f) (a : 109 ≤ x) (b : 85 ≤ f) : False :=
  exclude ⟨[(94,7)],
    [(78,13)],
    [(62,7),(63,20)],
    [(45,17),(48,30)]⟩
  ⟨[(70,6),(71,8)],
    [(54,6),(55,14),(57,15)],
    [(38,18),(42,23)],
    [(21,30),(29,35)]⟩
  h a b (by decide)

private theorem box4 {x f : Nat} (h : Arc x f) (a : 117 ≤ x) (b : 71 ≤ f) : False :=
  exclude ⟨[(102,7)],
    [(86,8),(87,12)],
    [(70,16),(73,18)],
    [(53,27)]⟩
  ⟨[(56,5),(57,9)],
    [(40,12),(43,17)],
    [(24,22),(30,24),(31,26)],
    [(7,37),(19,39)]⟩
  h a b (by decide)

private theorem box5 {x f : Nat} (h : Arc x f) (a : 131 ≤ x) (b : 42 ≤ f) : False :=
  exclude ⟨[(116,7)],
    [(100,12)],
    [(84,17)],
    [(67,26)]⟩
  ⟨[(27,8),(29,10)],
    [(11,19),(16,20),(17,21)],
    [(1,33),(7,34)],
    [(1,50)]⟩
  h a b (by decide)

private theorem box6 {x f : Nat} (h : Arc x f) (a : 160 ≤ x) (b : 1 ≤ f) : False :=
  exclude ⟨[(145,7)],
    [(129,11)],
    [(113,16)],
    [(96,23)]⟩
  ⟨[(1,20)],
    [(1,36)],
    [(1,52)],
    [(1,69)]⟩
  h a b (by decide)

private theorem ordered {x f : Nat} (h : Arc x f) (he : f ≤ x) : x+f ≤ 200 := by
  have hf := h.2.1
  by_cases a : x+f ≤ 200
  · exact a
  exfalso
  by_cases b0 : 98 ≤ f
  · exact box1 h (by omega) b0
  by_cases b1 : 93 ≤ f
  · exact box2 h (by omega) b1
  by_cases b2 : 85 ≤ f
  · exact box3 h (by omega) b2
  by_cases b3 : 71 ≤ f
  · exact box4 h (by omega) b3
  by_cases b4 : 42 ≤ f
  · exact box5 h (by omega) b4
  exact box6 h (by omega) hf

theorem limit {x f : Nat} (h : Arc x f) : x+f ≤ 200 := by
  by_cases c : f ≤ x
  · exact ordered h c
  obtain ⟨hx,hf,a,b,ha,hb,ca,cb⟩ := h
  have := ordered (x:=f) (f:=x) ⟨hf,hx,b,a,hb,ha,cb,ca⟩ (by omega)
  omega

theorem action {x f : Nat} (h : Arc x f) : 5*(x+f)+2 ≤ 14*63+10*12 := by
  have := limit h
  omega


-- New arithmetic, using the old six boxes without any new search.
theorem flipArc {x f : Nat} (h : Arc x f) : Arc f x := by
  obtain ⟨hx,hf,a,b,ha,hb,ca,cb⟩ := h
  exact ⟨hf,hx,b,a,hb,ha,cb,ca⟩

theorem orderedRemainder {x f : Nat} (h : Arc x f) (e : f≤x) :
    ((x%14=6 ∨ f%14=6) → x+f≤198) ∧
    ((x%14=7 ∨ f%14=7) → x+f≤199) := by
  have hf := h.2.1
  have m := limit h
  by_cases a : 101≤x
  · have v : f<98 := Nat.lt_of_not_ge (box1 h a)
    by_cases b : 104≤x
    · have w : f<93 := Nat.lt_of_not_ge (box2 h b)
      by_cases c : 109≤x
      · have z : f<85 := Nat.lt_of_not_ge (box3 h c)
        by_cases d : 117≤x
        · have y : f<71 := Nat.lt_of_not_ge (box4 h d)
          by_cases i : 131≤x
          · have q : f<42 := Nat.lt_of_not_ge (box5 h i)
            have : x<160 := Nat.lt_of_not_ge (fun v=>box6 h v hf)
            omega
          omega
        omega
      omega
    omega
  omega

def phi (x : Nat) : Int := if x%14=6 then -1 else (x%7:Int)
def offset (x : Nat) : Int := (x:Int)-phi x

theorem arcToll {x f y k : Nat} (h : Arc x f) (link : f+y+14*(k+1)=360) :
    7+5*(offset x-offset y)≤14*(5*(k:Int)-52) := by
  have t : (x%14=6 → x+f≤198) ∧ (x%14=7 → x+f≤199) := by
    by_cases g : f≤x
    · have := orderedRemainder h g; omega
    have := orderedRemainder (flipArc h) (by omega); omega
  have a := limit h
  have lo : -1≤phi x ∧ phi x≤6 ∧ (x:Int)%7=phi x%7 := by
    unfold phi
    split <;> omega
  have hi : -1≤phi y ∧ phi y≤6 ∧ (y:Int)%7=phi y%7 := by
    unfold phi
    split <;> omega
  have bad : phi x = -1 → x%14=6 := by unfold phi; split <;> omega
  have big : phi y = 6 → y%14=13 := by unfold phi; split <;> omega
  have low : phi x = 0 → x%7=0 := by unfold phi; split <;> omega
  have v : 1+phi y-phi x≤200-(x:Int)-f := by
    by_cases b : x%14=6
    · omega
    omega
  unfold offset
  omega

def surplus (k : Nat → Nat) (i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => 5*(k i:Int)-52 + surplus k (i+1) n

theorem concatenate (x f k : Nat → Nat) (i n : Nat)
    (a : ∀ j, i≤j → j<i+n → Arc (x j) (f j))
    (b : ∀ j, i≤j → j<i+n → f j+x (j+1)+14*(k j+1)=360) :
    7*(n:Int)+5*(offset (x i)-offset (x (i+n)))≤14*surplus k i n := by
  induction n generalizing i with
  | zero => simp [surplus]
  | succ n ih =>
    have w := arcToll (a i (by omega) (by omega)) (b i (by omega) (by omega))
    have q := ih (i+1) (fun j l t=>a j (by omega) (by omega)) (fun j l t=>b j (by omega) (by omega))
    rw [show i+1+n=i+(n+1) by omega] at q
    rw [surplus]; omega

theorem cycleBound (x f k : Nat → Nat) (n : Nat)
    (a : ∀ j, j<n → Arc (x j) (f j))
    (b : ∀ j, j<n → f j+x (j+1)+14*(k j+1)=360) (c : x n=x 0) :
    (n:Int)≤2*surplus k 0 n := by
  have w := concatenate x f k 0 n (fun j _ h=>a j (by omega)) (fun j _ h=>b j (by omega))
  rw [Nat.zero_add,c] at w
  omega
end NineArc
