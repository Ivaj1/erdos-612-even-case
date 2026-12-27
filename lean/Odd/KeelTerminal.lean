import Odd.KeelScale

namespace E612.Odd.Keel.Boxes
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

/-- Endpoints in the bounded part, before normalization. -/
structure Frame (p q : ℕ) (r w x y z g h e : ℚ) : Prop where
  rank : 42 ≤ r
  small : r ≤ 80
  pp : 1 ≤ p
  qq : 7 ≤ q
  ph : p ≤ 127
  qh : q ≤ 127
  large : 14 < max p q
  wp : 1 ≤ w
  wh : w ≤ 2*max (p:ℚ) q
  xp : 0 ≤ x
  zp : 0 ≤ z
  yp : 13*r ≤ y
  wide : 27*r-9 ≤ 2*(x+y)
  eq : x+y+z = 27*r-9+q
  xlim : 2*x ≤ 27*r+2*q
  ylim : 2*y ≤ 27*r-9+2*p
  room : e ≤ y-13*r-w
  cap : 2*e ≤ max (2*(p:ℚ)) (p+q)-2
  left : p*g = r*p-x
  right : q*h = r*q-y
  gap : 0 ≤ g+h
  last : z ≤ w*(r+h)

theorem terminal {p q : ℕ} {r w x y z g h e : ℚ} (f : Frame p q r w x y z g h e) :
    (r+1)*r/3 * max 0 (e-13) ≤
    p*g^2/2 + 3*q*h^2/2 + 2*(y-(27*r-9)/2)*h + (x+y-(27*r-9)/2)*(g+h) +
      (2*w*r*(r+1)-2*(r+1-h)*z) := by
  have cp : 0 < C := by norm_num [C]
  have rp : 0 < r := by linarith only [f.rank]
  have pp : (0:ℚ)<p := by exact_mod_cast f.pp
  have qq : (0:ℚ)<q := by exact_mod_cast (show 0<q from Nat.lt_of_lt_of_le (by decide) f.qq)
  have wp : 0 < w := by linarith only [f.wp]
  have hg : g≤r := by
    apply le_of_mul_le_mul_left _ pp
    linarith only [f.left,f.xp]
  have hh : h≤r := by
    apply le_of_mul_le_mul_left _ qq
    linarith only [f.right,f.yp,rp]
  let t := C/r
  have tp : 0 < t := div_pos cp rp
  have eq : r*t=C := mul_div_cancel₀ C rp.ne'
  have ts : 42*t ≤ C := by linarith only [eq,mul_le_mul_of_nonneg_right f.rank tp.le]
  have leg : z*t ≤ w*(C+h*t) := by
    rw [←eq,←add_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right f.last tp.le
  have xx : x*t = p*(C-g*t) := by
    linarith only [congrArg (fun a => a*t) f.left,congrArg (fun a => a*(p:ℚ)) eq]
  have yy : y*t = q*(C-h*t) := by
    linarith only [congrArg (fun a => a*t) f.right,congrArg (fun a => a*(q:ℚ)) eq]
  have gg := mul_nonneg f.gap tp.le
  have gh := mul_le_mul_of_nonneg_right hg tp.le
  have hh' := mul_le_mul_of_nonneg_right hh tp.le
  have lo := mul_le_mul_of_nonneg_right f.yp tp.le
  have hi := mul_le_mul_of_nonneg_right f.ylim tp.le
  have total := congrArg (fun a => a*t) f.eq
  let D := (y-(27*r-9)/2)*t
  have term : Terminal p q w (x*t) (y*t) (z*t) D (g*t) (h*t) t := by
    refine ⟨tp.le,ts,f.wp,f.wh,mul_nonneg f.zp tp.le,?_,leg,?_,?_,?_,?_,?_,?_,xx,yy⟩
    · linarith only [total,eq,tp]
    · linarith only [gg]
    · linarith only [hh',eq]
    · unfold D; linarith only [eq,lo,tp]
    · unfold D; linarith only [hi]
    · unfold D; linarith only [mul_le_mul_of_nonneg_right f.wide tp.le]
    · unfold D; linarith only [eq,tp]
  let s := decide (13<e)
  have pt : Point s p q (g*t) (h*t) := by
    refine ⟨f.pp,f.qq,f.ph,f.qh,?_,?_,?_,?_,term.gap,?_,?_,?_,?_,?_⟩
    · linarith only [gg,hh',eq]
    · linarith only [gh,eq]
    · linarith only [gg,gh,eq]
    · linarith only [hh',eq]
    · unfold s
      simp only [decide_eq_true_eq]
      split
      · rename_i q'
        exact_mod_cast (show (28:ℚ)<max (2*(p:ℚ)) (p+q) by linarith only [q',f.cap])
      exact f.large
    · rw [mul_assoc,←yy]
      unfold s
      simp only [decide_eq_true_eq]
      split
      · rename_i q'
        have b : 13*r+14 ≤ y := by linarith only [f.room,q',f.wp]
        linarith only [eq,mul_le_mul_of_nonneg_right b tp.le,mul_le_mul_of_nonneg_right f.small tp.le]
      linarith only [eq,lo]
    · rw [←xx]
      linarith only [eq,mul_le_mul_of_nonneg_right f.xlim tp.le,mul_le_mul_of_nonneg_left ts qq.le]
    · rw [←yy]
      linarith only [eq,hi,tp,mul_le_mul_of_nonneg_left ts pp.le]
    · rw [←xx,←yy]
      linarith only [term.sum,mul_nonneg f.zp tp.le,mul_le_mul_of_nonneg_left ts qq.le]
  have le : if s then 2*(e-13) ≤ max (2*(p:ℚ)) (p+q)-28 else e-13≤0 := by
    unfold s
    simp only [decide_eq_true_eq]
    split
    · linarith only [f.cap]
    · rename_i no; linarith only [no]
  have pay := payout pt term le
  unfold potential at pay
  unfold D at pay
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos tp)
  rw [←eq] at pay
  convert pay using 1 <;> ring

end E612.Odd.Keel.Boxes
