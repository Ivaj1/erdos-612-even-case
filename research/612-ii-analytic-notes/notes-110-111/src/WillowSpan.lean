import WillowEdge
namespace E612.Willow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
variable {r N E X Y Z B D L u v f g h q j i n m : Int}

def rate (i : Int) := if i<4 then -125 else if i≤11 then margin i else -57
def bands : Nat → Int
  | 0 => 0
  | n+1 => bands n + rate (n+2)
theorem net : 100≤bands 24 := by decide

def test (N E B i : Int) :=
   ∃ s : Site N E B,
     (i<4 ∧ ∃ q h f g, Edge s 13072 q h f g) ∨
     (4≤i ∧ i≤11 ∧ active s i) ∨
     (11<i ∧ ∃ q h f g, Edge s 13034 q h f g)

theorem localRate (a : test N E B i) : rate i*N≤10000*B := by
  obtain ⟨s,p⟩:=a
  unfold rate
  rcases p with ⟨x,q,h,f,g,w⟩|⟨x,y,m⟩|⟨x,q,h,f,g,w⟩
  · rw [ite_eq_left x];exact inner s w
  · rw [ite_eq_right (by omega : ¬ i<4),ite_eq_left y];exact core s x y m
  rw [ite_eq_right (by omega : ¬ i<4),ite_eq_right (by omega : ¬ i≤11)]
  exact outer s w

variable {F : Int → Int} {R a b : Int}
theorem walk (l : 0≤L) (p : ∀ j, a≤j → j<a+L → B≤10000*(F (j+1)-F j)) :
    L*B≤10000*(F (a+L)-F a) := by
  suffices w : ∀ j : Nat, (j:Int)≤L → (j:Int)*B≤10000*(F (a+j)-F a) by
    simpa [Int.toNat_of_nonneg l] using w L.toNat (by omega)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro e;rw [Int.natCast_succ,←Int.add_assoc,Int.add_mul,Int.one_mul]
    have :=p (a+j) (by omega) (by omega)
    have :=ih (by omega);omega

structure Route (N E r R g : Int) (F : Int → Int) : Prop where
  pos : 0<N
  left : 2*R+1≥r
  base : 100000000≤r
  leak : 0≤g ∧ 10000000*g≤r
  ends : 10000*(F (r+24*R)-F r)≤r*N
  move : ∀ i, 0≤i → i<24 → ∀ j, r+i*R≤j → j<r+i*R+R → -100*N≤F (j+1)-F j
  pay : ∀ i, 0≤i → i<24 → ∀ j, r+i*R+g≤j → j<r+i*R+R-g →
        test N E (F (j+1)-F j) (i+2)

theorem part (s : Route N E r R g F) (a0 : 0≤i) (a1 : i<24) :
    (R-2*g)*(rate (i+2)*N)-2000000*g*N≤10000*(F (r+i*R+R)-F (r+i*R)) := by
  have a:=s.leak; have b:=s.base;have c:=s.left
  have p:=walk (a:=r+i*R) (F:=F) (B:= -1000000*N) a.1
    (by intro j l u;have :=s.move i a0 a1 j l (by omega);omega)
  have q:=walk (a:=r+i*R+g) (F:=F) (B:=rate (i+2)*N) (show 0≤R-2*g by omega)
    (by intro j l u;exact localRate (s.pay i a0 a1 j l (by omega)))
  have h:=walk (a:=r+i*R+R-g) (F:=F) (B:= -1000000*N) a.1
    (by intro j l u;have :=s.move i a0 a1 j (by omega) (by omega);omega)
  rw [show r+i*R+g+(R-2*g)=r+i*R+R-g by omega] at q
  rw [show r+i*R+R-g+g=r+i*R+R by omega] at h
  grind

theorem whole (s : Route N E r R g F) {l : Nat} (y : l≤24) :
    (R-2*g)*(bands l*N)-l*2000000*g*N≤10000*(F (r+l*R)-F r) := by
  induction l with
  | zero => simp [bands]
  | succ l ih =>
    have h:=part (i:=l) s (by omega) (by omega)
    have v:=ih (by omega)
    rw [Int.natCast_succ,Int.add_mul _ _ R,Int.one_mul,←Int.add_assoc,bands];grind

theorem obstruction : ¬Route N E r R g F := by
  intro s
  have a:=s.leak;have b:=s.base;have c:=s.left
  have v:=whole s (l:=24) (by decide)
  have i:=s.ends
  have h:=Int.mul_le_mul_of_nonneg_right net (Int.le_of_lt s.pos)
  have e:=Int.mul_le_mul_of_nonneg_left h (show 0≤R-2*g by omega)
  have :=Int.mul_pos (show 0<(R-2*g)*100-24*2000000*g-r by omega) s.pos
  change (R-2*g)*(bands 24*N)-(24:Int)*2000000*g*N≤10000*(F (r+24*R)-F r) at v
  grind

end E612.Willow
