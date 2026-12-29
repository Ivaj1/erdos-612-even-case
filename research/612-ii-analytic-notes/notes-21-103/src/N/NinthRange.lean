import NinthDir
namespace E612.Ninth
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

def first (b : Rat) := min b 1
def ind (x b : Rat) := x+11/4*(b-first b)+4*first b
def second (x b : Rat) := min (first b) (max 0 ((3*ind x b-20)/22))
def guide (x b : Rat) := ind x b-7/5*second x b
def third (x b : Rat) := min (second x b) (max 0 ((5*guide x b-36)/22))
def terminal (x b : Rat) := guide x b-8/5*third x b
def guard (x b : Rat) := max ((12-terminal x b)/12) ((12-terminal x b)/11-third x b/24)

def extent (b : Rat) := min (min (32/5) (36/5-b)) ((16+4*b)/3)
def top (b : Rat) := guard (extent b) b+3*extent b/100-1/50

theorem best (no : 0≤B) (ord : B≤A) (bound : A+B≤36/5)
    (wide : A≤32/5) (skew : 3*A≤16+4*B) :
    top B-3*A/100+1/50≤guard A B := by
  unfold top guard terminal third guide second ind first extent
  simp only [Rat.max_def,Rat.min_def]
  grind (branches := 2800)

theorem outer (na : 0≤A) (nb : 0≤B) (tot : A+B≤12) : guard A B≤(12-A-B)/11 := by
  unfold guard terminal third guide second ind first
  simp only [Rat.max_def,Rat.min_def]
  grind
end E612.Ninth
