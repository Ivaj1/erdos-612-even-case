import Std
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

#print axioms action


/- Concrete sharpness and comparison examples. Each point stores a width
and its assigned excess. The two exterior widths 5 have label 1. -/
def checkInner (r : Nat) (exactTest : Bool) : List Point → Bool
  | a::b::c::rest =>
    let m := (b.1-1)/b.2+1
    let ineq := b.1 + (a.1-(2*r-m)*a.2) + (c.1-(2*r-m)*c.2) ≤ m*b.2
    decide (0 < b.1 ∧ 0 < b.2 ∧ a.1+b.1+c.1=30*r-10+b.2 ∧
      a.1*b.2+b.1*a.2 ≤ 2*r*a.2*b.2 ∧ b.1*c.2+c.1*b.2 ≤ 2*r*b.2*c.2 ∧
      (exactTest = true → m ≤ 2*r ∧ ineq)) && checkInner r exactTest (b::c::rest)
  | _ => true

def shape (x f : Nat) (rows : List Point) :=
  rows.length == 29 && rows[0]? == some (5,1) && rows[28]? == some (5,1) &&
  (rows[1]?.map Prod.fst) == some x && (rows[27]?.map Prod.fst) == some f &&
  ([2,5,8,11,14,17,20,23,26].map (fun i => (rows[i]?.getD (0,0)).2)) ==
    [16,17,17,18,17,18,17,17,16]

def at11 : List Point :=
  [(5,1),
    (100,14),(229,16),(7,1),
    (85,11),(239,17),(13,2),
    (70,10),(247,17),(20,3),
    (56,7),(251,18),(31,4),
    (42,6),(253,17),(42,6),
    (31,4),(251,18),(56,7),
    (20,3),(247,17),(70,10),
    (13,2),(239,17),(85,11),
    (7,1),(229,16),(100,14),
    (5,1)]

def at12 : List Point :=
  [(5,1),
    (100,14),(259,16),(7,1),
    (85,11),(269,17),(13,2),
    (70,10),(277,17),(20,3),
    (56,7),(281,18),(31,4),
    (42,6),(283,17),(42,6),
    (31,4),(281,18),(56,7),
    (20,3),(277,17),(70,10),
    (13,2),(269,17),(85,11),
    (7,1),(259,16),(100,14),
    (5,1)]

def pair12 : List Point :=
  [(5,1),
    (102,13),(256,16),(8,1),
    (87,11),(266,17),(14,2),
    (72,10),(274,17),(21,3),
    (58,7),(278,18),(32,4),
    (44,7),(281,17),(42,6),
    (33,4),(279,18),(56,7),
    (22,3),(275,17),(70,9),
    (14,2),(268,17),(85,11),
    (8,2),(259,16),(99,13),
    (5,1)]

def at13 : List Point :=
  [(5,1),
    (102,13),(286,16),(8,1),
    (87,11),(296,17),(14,2),
    (72,9),(303,17),(22,3),
    (58,7),(307,18),(33,4),
    (44,6),(309,17),(44,6),
    (33,4),(307,18),(58,7),
    (22,3),(303,17),(72,9),
    (14,2),(296,17),(87,11),
    (8,1),(286,16),(102,13),
    (5,1)]

theorem smallArcs :
    shape 100 100 at11 = true ∧ checkInner 11 true at11 = true ∧
    shape 100 100 at12 = true ∧ checkInner 12 true at12 = true ∧
    shape 102 99 pair12 = true ∧ checkInner 12 false pair12 = true ∧
    checkInner 12 true pair12 = false ∧
    shape 102 102 at13 = true ∧ checkInner 13 true at13 = true := by decide

/-- Raw arithmetic behind a connector of k flat triples. -/
theorem match_cost (r k x f C : Int) (h : f+x+14*(k+1)=30*r) :
    14*(C+5*k+5-10*r) = 14*C+10*r-5*(f+x) := by grind

#print axioms side_of_contact
#print axioms smallArcs
#print axioms match_cost
end NineArc


namespace NineArc
/-- Two consecutive large layers with equal excess q, flanked by
the same width s with excess 1. Only the three pair tests are used. -/
theorem flat {r t q s x y : Int} (hr : 2 ≤ r) (ht : 2 ≤ t) (hq : 1 ≤ q)
    (htot : x+y+s=(3*r-1)*t+q) (hmid : x+y ≤ 2*r*q)
    (hl : x+q*s ≤ 2*r*q) (hj : y+q*s ≤ 2*r*q) :
    3*t ≤ 2*q := by
  have bound : (3*r-1)*t+q ≤ (2*q+1)*r := by
    by_cases h : s ≤ r
    · grind
    have := Int.mul_nonneg (show 0 ≤ s-r by omega) (show 0 ≤ 2*q-1 by omega)
    grind
  apply Classical.byContradiction
  intro hn
  have := Int.mul_nonneg (show 0 ≤ 2*r-1 by omega) (show 0 ≤ 3*t-2*q-1 by omega)
  grind

/-- At multiplier 11 a first triple (p,16,w) with p+w ≤ 16
already fails. -/
theorem no_opening {r x y z p w : Int} (hr : 2 ≤ r) (_hp : 1 ≤ p)
    (hz : 1 ≤ z) (hs : p+w ≤ 16)
    (tot : x+y+z=(3*r-1)*11+16)
    (l : 16*x+y*p ≤ 32*r*p) (b : y*w+16*z ≤ 32*r*w) (hw : 1 ≤ w) :
    False := by
  have h : 0 ≤ 32*r-y := by
    apply Int.nonneg_of_mul_nonneg_right _ (show 0 < w by omega)
    grind
  have := Int.mul_nonneg h (show 0 ≤ 16-p-w by omega)
  grind

#print axioms flat
#print axioms no_opening
end NineArc

