import CoralRay
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

structure Price (r : Int) (P : Int → Int → Rat) : Prop where
  entry : ∀ {A B}, sector r A B → 1≤B → B≤A → 2*P A B≤ -(tag r A B:Rat)
  zero : ∀ A, 0≤P A A
  move : ∀ {L x y z R p q w}, L≤x → z≤R → Window r L x y z R p q w →
    P R z-P x L≤((p+q+w-27:Int):Rat)

theorem pathPrice (f : Price r P) (s : Road r upper x L A B i j) :
    P A B-P x L≤(i:Rat) := by
  induction s with
  | stop v => grind
  | move v w t ih =>
    have :=f.move v (ends t).1 w
    grind

def chord (P : Int → Int → Rat) (x z i : Int) :=
  P (x-13*i) z-P x (z-2*i)

theorem bend (s : guards k e) (f : Price (165*k+e) P) :
    let x:=1910*k+14*e-3
    let z:=159*k+e-3
    chord P x z 1≤0 ∧ 6*(k:Rat)+3≤chord P x z (62*k+e) := by
  have a:=pathPrice f (leftRay s)
  have b:=pathPrice f (rightRay s)
  have c:=f.zero (511*k+e-3)
  have d:=entrySign s
  have g:=key s
  unfold guards at s
  have v:=f.entry (A:=2222*k+14*e-3) (B:=11*k-e-3) (by unfold sector;omega) (by omega) (by omega)
  have w:=f.move (by omega) g.2 g.1
  have :=Rat.intCast_le_intCast.mpr d
  dsimp only [chord]
  constructor <;> grind

theorem someJump {F : Int → Rat} (a : 1≤n) (f : F 1≤0)
    (u : 3*(n:Rat)<32*F n) :
    ∃ i : Int, 1≤i ∧ i<n ∧ 3<32*(F (i+1)-F i) := by
  apply Classical.byContradiction
  intro v
  have aux (j : Nat) (h : (j:Int)+1≤n) : 32*F ((j:Int)+1)≤3*((j:Rat)+1) := by
    induction j with
    | zero => simp;grind
    | succ j ih =>
      have t:=ih (by omega)
      have e : 32*(F ((j:Int)+1+1)-F ((j:Int)+1))≤3 := by
        have z : ¬3<32*(F ((j:Int)+1+1)-F ((j:Int)+1)) := fun i => v ⟨(j:Int)+1,by omega,by omega,i⟩
        grind
      grind
  have h : ((n-1).toNat:Int)+1=n := by omega
  have t:=aux (n-1).toNat (by omega)
  have q:=congrArg (fun z:Int => (z:Rat)) h
  rw [h] at t
  grind

theorem jump (s : guards k e) (f : Price (165*k+e) P) :
    let x:=1910*k+14*e-3
    let z:=159*k+e-3
    ∃ i : Int, 1≤i ∧ i<62*k+e ∧ 3<32*(chord P x z (i+1)-chord P x z i) := by
  obtain ⟨a,b⟩:=bend s f
  unfold guards at s
  have :=Rat.intCast_le_intCast.mpr (show 62*k+e≤64*k by omega)
  exact someJump (by omega) a (by grind)
end E612.Coral
