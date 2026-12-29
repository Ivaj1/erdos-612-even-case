import BeachTrade
namespace E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}
variable {H J K M N : Pt} {a p q : Int}
variable {n₀ v₀ h₀ h k l o s u : Int}

def core (r t L x : Int) := min (min L x) (3*(t*r)-L-x)
def spread (t L x z R n b : Int) := 3*b-(x-L)-(z-R)+(2*t-2)*n

inductive Route (r t k : Int) : Int → Int → Int → Int → Int → Int → Prop where
| nil (L x : Int) : Route r t k L x L x 0 0
| walk {L x f g z R n b : Int} :
  Route r t k f g z R n b →
  Route r t k L x z R n (hop L x f g+b)
| read {L x y z R p n b : Int} :
  L+x+y=t*(3*r-1)+p → 1≤p → x≤k*p →
  Route r t k x y z R n b →
  Route r t k L x z R (n+1) (x-t*r+b)

theorem widthSum (r t : Int) : t*(3*r-1)=3*(t*r)-t := by grind

theorem transfer (r t L x f g : Int) :
    core r t L x-core r t f g ≤ spread t L x f g 0 (hop L x f g) ∧
    0≤spread t L x f g 0 (hop L x f g) := by
  simp only [core,spread,hop,Int.mul_zero];omega

theorem turnCost (e : L+x+y=t*(3*r-1)+p) (m : 1≤p) (a : 1≤t) :
    core r t L x-core r t x y ≤ spread t L x x y 1 (x-t*r) ∧
    0≤spread t L x x y 1 (x-t*r) := by
  have :=widthSum r t
  simp only [core,spread,Int.mul_one];omega

theorem add (t L x f g z R n m b c : Int) :
    spread t L x z R (n+m) (b+c)=spread t L x f g n b+spread t f g z R m c := by
  unfold spread;grind

theorem charge (a : 1≤t) (u : Route r t k L x z R n₀ b) :
    0≤n₀ ∧ 0≤spread t L x z R n₀ b ∧ core r t L x-core r t z R≤spread t L x z R n₀ b := by
  induction u with
  | nil => simp [spread];omega
  | @walk L x f g z R n e _ ih =>
    have :=transfer r t L x f g
    have j:=add t L x f g z R 0 n (hop L x f g) e
    rw [Int.zero_add] at j;omega
  | @read L x y z R p n e q f _ _ ih =>
    have :=turnCost q f a
    have j:=add t L x x y z R 1 n (x-t*r) e
    rw [Int.add_comm 1 n] at j;omega

theorem recorded (p : Scan r t A X xs Z B) (q : ∀ J∈xs, J.k≤k) :
    Route r t k A.a X.a Z.a B.a xs.length (fee r t xs) := by
  induction xs generalizing A X with
  | nil =>
    rw [Scan] at p;obtain ⟨rfl,rfl⟩:=p
    simpa [fee] using Route.nil (r:=r) (t:=t) (k:=k) A.a X.a
  | cons J xs ih =>
    rw [Scan] at p;obtain ⟨rfl,Y,h,g⟩:=p
    have y:=ih g (fun D e=>q D (by simp [e]))
    have hp:=h.1.2.2.1
    have a:=Int.mul_le_mul_of_nonneg_right (q X (by simp)) (show 0≤X.u by omega)
    have v:=Route.read h.2.1 hp (show X.a≤k*X.u by have :=h.1.2.2.2.2.2;omega) y
    rw [List.length_cons,Int.natCast_succ,show fee r t (X::xs)=X.a-t*r+fee r t xs by
      simp [fee];grind]
    exact v
end E612.Beach
