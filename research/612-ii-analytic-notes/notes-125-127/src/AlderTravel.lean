import AlderIntegral
namespace E612.Alder
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


theorem shift (g : Gate r L x y z R p q w) :
    width x L-width R z=10000*speed p q w := by
  have :=g.hi;have :=g.lo;unfold width speed;omega

theorem toll (hr : 250≤r) (g : Gate r L x y z R p q w)
    (a : 0<n) (nn : n=speed p q w)
    (i0 : 0≤j) (d0 : j<width x L) (d1 : width R z≤j)
    (f : strip r h j n (point n (width x L) L z j)) :
    -45000*bill p q w≤n*rate r h j ∧
    -3*(150000*bill p q w+change r x L R z)≤
      10*n*(rate r h j-(bend r (j+1)-bend r j)) := by
  subst n
  obtain ⟨b,c,d⟩:=movement g a
  have u:=Int.mul_nonneg (show 0≤speed p q w by omega) (rateRange r h j).1
  have y:=Int.mul_le_mul_of_nonneg_left (show (tilt r j:Int)≤13 by have := (kink hr j).2.2.2;omega) (show 0≤speed p q w by omega)
  rw [(kink hr j).1]
  by_cases k : 56000*r≤j
  · have o : 0≤bill p q w := by
      by_cases b0 : bill p q w<0
      · have :=lossBound g (by unfold bill at *;omega) (by unfold width at *;omega);omega
      omega
    have e : (tilt r j:Int)=6 := by unfold tilt;split <;>first|omega|split <;>omega
    rw [tail hr k h,e];grind
  by_cases v : bill p q w≤2
  · have pay:=(least r h j).1.2.2.2 _ _ _ _ _
        (view hr g a rfl v i0 (by omega) (by omega) d1 rfl f)
    unfold Pay at pay
    rcases c with c|c <;>grind
  grind

theorem trip (hr : 250≤r) (g : Gate r L x y z R p q w)
    (a : 0<n) (nn : n=speed p q w)
    (i0 : 0≤i) (d0 : i≤width x L) (d1 : width R z≤i)
    (f : ∀j,i≤j → j≤width x L → strip r h j n (point n (width x L) L z j)) :
    -45000*bill p q w*(width x L-i)≤n*(area r h (width x L)-area r h i) ∧
    -3*(150000*bill p q w+change r x L R z)*(width x L-i)≤
      10*n*(area r h (width x L)-area r h i-bend r (width x L)+bend r i) := by
  have k:=walk (fun j=>n*area r h j+45000*bill p q w*j) i0 d0 (by
    intro j l e
    have :=(toll hr g a nn (by omega) e (by omega) (f j l (by omega))).1
    rw [←areaStep r h (show 0≤j by omega)] at this
    grind)
  have z0:=walk (fun j=>10*n*(area r h j-bend r j)+3*(150000*bill p q w+change r x L R z)*j) i0 d0 (by
    intro j l e
    have :=(toll hr g a nn (by omega) e (by omega) (f j l (by omega))).2
    rw [←areaStep r h (show 0≤j by omega)] at this
    grind)
  grind

end E612.Alder
