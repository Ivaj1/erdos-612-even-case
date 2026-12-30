import AspenPieces
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


theorem stair (a : 0≤i) (b : i≤j) (v : ∀k,i≤k → k<j → c≤rate 150 12900000 k) :
    c*(j-i)≤area 150 12900000 j-area 150 12900000 i := by
  have e:= walk (fun k=>area 150 12900000 k-c*k) a b (by
    intro k h t
    have :=areaStep 150 12900000 (show 0≤k by omega)
    have :=v k h t;grind)
  grind

theorem assemble (F : Int → Int) (z0 : F 0=0)
    (e0 : 5625*(378369-0)≤F 378369-F 0)
    (e1 : 6429*(1193371-378369)≤F 1193371-F 378369)
    (e2 : 5000*(1227679-1193371)≤F 1227679-F 1193371)
    (e3 : 4650*(1438505-1227679)≤F 1438505-F 1227679)
    (e4 : 6018*(2077273-1438505)≤F 2077273-F 1438505)
    (e5 : 6900*(2100000-2077273)≤F 2100000-F 2077273)
    (e6 : 6429*(2742771-2100000)≤F 2742771-F 2100000)
    (e7 : 4500*(2856429-2742771)≤F 2856429-F 2742771)
    (e8 : 6000*(3760818-2856429)≤F 3760818-F 2856429)
    (e9 : 5625*(4033707-3760818)≤F 4033707-F 3760818)
    (e10 : 6715*(4200000-4033707)≤F 4200000-F 4033707)
    (e11 : 6429*(4327990-4200000)≤F 4327990-F 4200000)
    (e12 : 4500*(4479093-4327990)≤F 4479093-F 4327990)
    (e13 : 5683*(5253029-4479093)≤F 5253029-F 4479093)
    (e14 : 4500*(6007501-5253029)≤F 6007501-F 5253029)
    (e15 : 3863*(8006731-6007501)≤F 8006731-F 6007501)
    (e16 : 2432*(8400000-8006731)≤F 8400000-F 8006731)
    (e17 : 1800*(10610000-8400000)≤F 10610000-F 8400000) : 47196273582≤F 10610000 := by omega

theorem ascent : 47196273582≤area 150 12900000 10610000 := by
  have e0:=stair (i:=0) (j:=378369) (c:=5625) (by decide) (by decide) (fun _ h k=>piece0 h k)
  have e1:=stair (i:=378369) (j:=1193371) (c:=6429) (by decide) (by decide) (fun _ h k=>piece1 h k)
  have e2:=stair (i:=1193371) (j:=1227679) (c:=5000) (by decide) (by decide) (fun _ h k=>piece2 h k)
  have e3:=stair (i:=1227679) (j:=1438505) (c:=4650) (by decide) (by decide) (fun _ h k=>piece3 h k)
  have e4:=stair (i:=1438505) (j:=2077273) (c:=6018) (by decide) (by decide) (fun _ h k=>piece4 h k)
  have e5:=stair (i:=2077273) (j:=2100000) (c:=6900) (by decide) (by decide) (fun _ h k=>piece5 h k)
  have e6:=stair (i:=2100000) (j:=2742771) (c:=6429) (by decide) (by decide) (fun _ h k=>piece6 h k)
  have e7:=stair (i:=2742771) (j:=2856429) (c:=4500) (by decide) (by decide) (fun _ h k=>piece7 h k)
  have e8:=stair (i:=2856429) (j:=3760818) (c:=6000) (by decide) (by decide) (fun _ h k=>piece8 h k)
  have e9:=stair (i:=3760818) (j:=4033707) (c:=5625) (by decide) (by decide) (fun _ h k=>piece9 h k)
  have e10:=stair (i:=4033707) (j:=4200000) (c:=6715) (by decide) (by decide) (fun _ h k=>piece10 h k)
  have e11:=stair (i:=4200000) (j:=4327990) (c:=6429) (by decide) (by decide) (fun _ h k=>piece11 h k)
  have e12:=stair (i:=4327990) (j:=4479093) (c:=4500) (by decide) (by decide) (fun _ h k=>piece12 h k)
  have e13:=stair (i:=4479093) (j:=5253029) (c:=5683) (by decide) (by decide) (fun _ h k=>piece13 h k)
  have e14:=stair (i:=5253029) (j:=6007501) (c:=4500) (by decide) (by decide) (fun _ h k=>piece14 h k)
  have e15:=stair (i:=6007501) (j:=8006731) (c:=3863) (by decide) (by decide) (fun _ h k=>piece15 h k)
  have e16:=stair (i:=8006731) (j:=8400000) (c:=2432) (by decide) (by decide) (fun _ h k=>piece16 h k)
  have e17:=stair (i:=8400000) (j:=10610000) (c:=1800) (by decide) (by decide) (fun _ h k=>piece17 h k)
  exact assemble (area 150 12900000) (areaZero 150 12900000) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17

theorem broken :
    643*14850000000≤22*(price 150 1067 6-price 150 1080 1-14850000000*Harbor.cost 8 150 9 14 1) := by
  have p:=earned (r:=150) (h:=12900000) (H:=alt 150 1067 6) 10610000
    (by decide) (by decide) (by decide)
  have :=ascent
  have big : 27138273582≤Q 150 1067 6 := by
    unfold Q; rw [show width 1067 6=10610000 by decide]
    rw [show alt 150 1067 6=19586000 by decide] at p ⊢;omega
  have j : 37500000*roof 150 1067 6≤gross 150 1067 6 := by
    unfold gross
    have e : 37500000*roof 150 1067 6≤495000*width 1067 6+11*(3*150-1)*27138273582 := by decide
    omega
  have k : 643*14850000000 = 22*(37500000*roof 150 1067 6-37500000*roof 150 1080 1-
       14850000000*Harbor.cost 8 150 9 14 1) := by decide
  rw [plus (by decide : (6:Int)≤1067),plus (by decide : (1:Int)≤1080)]
  unfold limb;omega

def exampleA (j:Nat) : Int := [7184,7184,1,1080,2520,6,1067,7184,7184].getD (j%9) 0
def exampleU (j:Nat) : Int := [17960,10777,4673,9,14,1,4665,11843,17960].getD (j%9) 0
def exampleK (j:Nat) : Int := [1,1,1,120,180,6,1,1,1].getD (j%9) 0

def goodAt (i : Nat) : Prop :=
  (1≤exampleA i ∧ exampleA i≤7184 ∧ 0<exampleU i ∧
   exampleA i+exampleA (i+1)+exampleA (i+2)=3592+exampleU (i+1) ∧
   HalfCore.Contact 150 (exampleA i) (exampleA (i+1)) (exampleA (i+2))
     (exampleU i) (exampleU (i+1)) (exampleU (i+2)) (exampleK (i+1)))
instance (i : Nat) : Decidable (goodAt i) := by unfold goodAt HalfCore.Contact;infer_instance
theorem witnessed (i : Nat) : goodAt i := by
  have t : ∀j:Fin 9,goodAt j.val := by decide +kernel
  have k:=t ⟨i%9,by omega⟩
  change goodAt (i%9) at k
  unfold goodAt exampleA exampleU exampleK at *
  rw [show i%9%9=i%9 by omega,show (i%9+1)%9=(i+1)%9 by omega,show (i%9+2)%9=(i+2)%9 by omega] at k
  exact k

theorem surplus : HalfCore.total exampleA 0 9-8*150*9=22610 := by decide +kernel


theorem whole :
    HalfCore.per 9 exampleA ∧ HalfCore.per 9 exampleU ∧
    (∀i,1≤exampleA i ∧ exampleA i≤2*(8*(3*150-1))) ∧ (∀i, 0<exampleU i) ∧
    (∀i,exampleA i+exampleA (i+1)+exampleA (i+2)=8*(3*150-1)+exampleU (i+1)) ∧
    HalfCore.Checks 150 exampleA exampleU := by
  refine ⟨?_,?_,fun i=>⟨(witnessed i).1,(witnessed i).2.1⟩,fun i=>(witnessed i).2.2.1,
    fun i=>(witnessed i).2.2.2.1,fun i=>⟨_,(witnessed i).2.2.2.2⟩⟩
  · intro i;unfold exampleA;rw [show (i+9)%9=i%9 by omega]
  intro i;unfold exampleU;rw [show (i+9)%9=i%9 by omega]

theorem obstacle : Harbor.mark 8 150 exampleA 2 ∧ Harbor.mark 8 150 exampleA (2+3) ∧
    643*14850000000≤22*(price 150 (exampleA 6) (exampleA 5)-price 150 (exampleA 3) (exampleA 2)
      -14850000000*Harbor.cost 8 150 (exampleU 3) (exampleU 4) (exampleU 5)) :=
  ⟨by unfold Harbor.mark Harbor.lit;decide,by unfold Harbor.mark Harbor.lit;decide,broken⟩

end E612.Aspen
