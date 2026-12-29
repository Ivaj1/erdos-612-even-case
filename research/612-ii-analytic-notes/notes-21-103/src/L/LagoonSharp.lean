import LagoonPath
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

def family (k x L : Int) := 1≤k ∧ 4449*k≤x ∧ x≤4500*k ∧ 250*k≤L ∧ L≤256*k+3

theorem down (s : family k x L) :
    Window (1000*k) L x (27000*k+2-x-L) (L+3) (x-13) 11 14 1 ∧ x≤(2000*k-L)*11 := by
  unfold family at s
  refine ⟨⟨?_,⟨(x+10)/11,?_⟩,⟨(27000*k+15-x-L)/14,?_⟩,⟨L+3,?_⟩⟩,by omega⟩
  · constructor <;> try unfold sector
    all_goals omega
  · omega
  · unfold HalfCore.Contact;omega
  omega

theorem up (s : family k x L) :
    Window (1000*k) L x (27000*k+7-x-L) (L-3) (x-12) 16 13 1 ∧ x≤(2000*k-L)*16 := by
  unfold family at s
  refine ⟨⟨?_,⟨(x+15)/16,?_⟩,⟨(27000*k+19-x-L)/13,?_⟩,⟨L-3,?_⟩⟩,by omega⟩
  · constructor <;> try unfold sector
    all_goals omega
  · omega
  · unfold HalfCore.Contact;omega
  omega

theorem sample (t : 0≤i) (v : i<k) :
    let x:=4500*k-51*i
    let L:=250*k+6*i
    Stage (1000*k) x L (x-51) (L+6) 11 14 1 0 3 := by
  let x:=4500*k-51*i
  let L:=250*k+6*i
  have a:=down (k:=k) (x:=x) (L:=L) (by unfold family x L;omega)
  have b:=down (k:=k) (x:=x-13) (L:=L+3) (by unfold family x L;omega)
  have c:=down (k:=k) (x:=x-26) (L:=L+6) (by unfold family x L;omega)
  have d:=up (k:=k) (x:=x-39) (L:=L+9) (by unfold family x L;omega)
  unfold x L at *
  refine ⟨by omega,⟨_,_,_,a.1,1,2,?_,by omega⟩,by omega⟩
  have s4:=Below.move (by omega) (h:=3) (by omega) d.1 (.stop (by omega) (by omega))
  simp +arith only at s4
  have s3:=Below.move (by omega) (h:=2) (by omega) c.1 (by simpa +arith [Int.max_def] using s4 : Below _ _ _ _ _ 3 0 _)
  simp +arith only at s3
  have s2:=Below.move (by omega) (h:=1) (by omega) b.1 (by simpa +arith [Int.max_def] using s3 : Below _ _ _ _ _ 2 1 _)
  simpa +arith [Int.max_def] using s2

theorem append (s : Below r x L A B M N h) (t : Below r A B C D a b (h-M)) :
    Below r x L C D (M+a) (N+b) h := by
  induction s with
  | stop v g => simpa using t
  | move i j w s ih =>
    have u:=ih (by rw [Int.sub_sub];exact t)
    simpa only [Int.add_assoc] using Below.move i j w u

theorem sharp (s : 1≤k) :
    Below (1000*k) (4500*k) (250*k) (4449*k) (256*k) 0 (3*k) 0 := by
  have aux (n : Nat) (i : Int) (l : 0≤i) (d : i+n=k) :
      Below (1000*k) (4500*k-51*i) (250*k+6*i) (4449*k) (256*k) 0 (3*(n:Int)) 0 := by
    induction n generalizing i with
    | zero =>
      rw [show i=k by omega]
      simpa +arith using (Below.stop (r:=1000*k) (A:=4449*k) (B:=256*k) (h:=0) (by omega) (by omega))
    | succ n ih =>
      have t:=paid (sample l (k:=k) (by omega))
      have u:=ih (i+1) (by omega) (by omega)
      simp +arith only at t u
      simpa +arith using append t u
  simpa +arith [Int.toNat_of_nonneg (show 0≤k by omega)] using aux k.toNat 0 (by omega) (by omega)
end E612.Lagoon
