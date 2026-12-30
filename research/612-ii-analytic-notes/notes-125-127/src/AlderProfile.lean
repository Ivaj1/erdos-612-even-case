import AlderInsert
namespace E612.Alder
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}

def Pay (r j p q w a : Int) :=
    -45000*bill p q w≤speed p q w*a ∧
    300*tilt r j*speed p q w+3000*(q-w-4*(q-p)-15*bill p q w)≤speed p q w*a

def Good (r h j a : Int) :=
  0≤a ∧
  (56000*r≤j → 1800≤a) ∧
  (h≤110000*r → 300*tilt r j-1000≤a) ∧
  ∀ n Y p q w, View r h j n Y p q w → Pay r j p q w a

theorem firstInt (P : Int → Prop) (u : 0≤A) (z : P A) :
    ∃i, 0≤i ∧ P i ∧ ∀j,0≤j → P j → i≤j := by
  suffices ∀m:Nat, ∀k:Int,0≤k → k≤m → P k → ∃i, 0≤i ∧ P i ∧ ∀j,0≤j → P j → i≤j from
    this A.toNat A u (by omega) z
  intro m;induction m with
  | zero => intro k a b c;exact ⟨k,a,c,fun _ _ _=>by omega⟩
  | succ m ih =>
    intro k a b c
    by_cases e : ∃j:Int,0≤j ∧ j<k ∧ P j
    · obtain ⟨j,l,t,v⟩:=e;exact ih j l (by omega) v
    refine ⟨k,a,c,?_⟩
    intro j l v;by_cases h : k≤j
    · exact h
    exact False.elim (e ⟨j,l,by omega,v⟩)

theorem base (r h j : Int) : Good r h j 18000 := by
  have b : (tilt r j:Int)≤13 := by unfold tilt;split <;> first | omega | split <;> omega
  refine ⟨by omega,by omega,by omega,?_⟩
  intro n Y p q w v
  have :=Int.mul_le_mul_of_nonneg_right b (show 0≤speed p q w by have :=v.sp;omega)
  have t : -45000*bill p q w≤18000*speed p q w ∧
      3900*speed p q w+3000*(q-w-4*(q-p)-15*bill p q w)≤18000*speed p q w := by
    have :=v.hp;have :=v.hw;have :=v.hq;have :=v.steps;have :=v.f1;have :=v.f2;have :=v.sp
    unfold speed bill at *;omega
  unfold Pay;grind

noncomputable def rate (r h j : Int) := Classical.choose (firstInt _ (by decide : (0:Int)≤18000) (base r h j))
theorem least (r h j : Int) :
    Good r h j (rate r h j) ∧ ∀a,Good r h j a → rate r h j≤a := by
  have t:=(firstInt _ (by decide : (0:Int)≤18000) (base r h j)).choose_spec
  exact ⟨t.2.1,fun a f=>t.2.2 a f.1 f⟩
theorem rateRange (r h j : Int) : 0≤rate r h j ∧ rate r h j≤18000 :=
  ⟨(least r h j).1.1,(least r h j).2 _ (base r h j)⟩
theorem lower (r j : Int) (u : b≤h) : rate r h j≤rate r b j := by
  apply (least r h j).2
  obtain ⟨p,q,f,g⟩:=(least r b j).1
  refine ⟨p,q,fun t=>f (by omega),?_⟩
  intro n Y p q w v
  apply g n Y p q w
  have y:=Int.mul_le_mul_of_nonneg_left (show b-1≤h-1 by omega)
    (show 0≤3000*n by have :=v.pos;omega)
  exact { v with bar:=Int.le_trans y v.bar }

theorem tail (hr : 250≤r) (b : 56000*r≤j) (h : Int) :
    rate r h j=1800 := by
  have a:=(least r h j).1.2.1 b
  apply Int.le_antisymm _ a
  apply (least r h j).2
  have t : tilt r j=6 := by unfold tilt;split <;>first|omega|split <;>omega
  exact ⟨by omega,by omega,by omega,fun _ _ _ _ _ g=>False.elim (by have :=g.top;omega)⟩

noncomputable def addRate (r h : Int) : Nat → Int
  | 0 => 0
  | n+1 => addRate r h n + rate r h n
noncomputable def area (r h d : Int) := addRate r h d.toNat
theorem areaStep (r h : Int) (b : 0≤j) :
    area r h (j+1)-area r h j=rate r h j := by
  unfold area
  rw [show (j+1).toNat=j.toNat+1 by omega,addRate,show (j.toNat:Int)=j by omega];omega
theorem areaZero (r h : Int) : area r h 0=0 := by rfl

def Scalar (r : Int) :=
  ∀h:Int,0≤h → h≤180000*r → 3000*h+area r h (56000*r)≤547800000*r

end E612.Alder
