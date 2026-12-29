import MoorRule
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

def deep (r b : Int) : List Piece :=
  [⟨324*r+46*b,2420,2320⟩,
   ⟨989*r-26*b,2420,2685⟩,
   ⟨1201*r-52*b,2420,2320⟩,
   ⟨1031*r+71*b,3600,0⟩,
   ⟨1956*r-32*b,2500,2320⟩,
   ⟨1736*r+66*b,3600,0⟩,
   ⟨2319*r-8*b,1630,2685⟩,
   ⟨2193*r+93*b,3000,0⟩,
   ⟨2662*r+26*b,2560,2040⟩,
   ⟨2666*r+90*b,2560,0⟩,
   ⟨3445*r-15*b,1810,2320⟩,
   ⟨3303*r+64*b,3000,0⟩,
   ⟨3751*r,840,2685⟩,
   ⟨3936*r+97*b,3000,0⟩,
   ⟨5643*r+131*b,2000,0⟩,
   ⟨8500*r,1000,0⟩]

theorem deepWorks (h : Shift r b) (i : 4*b≥9*r) : Works r b 0 (deep r b) := by
  unfold Shift at h
  simp only [deep,Works]
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  trivial

theorem deepLeaves (h : Shift r b) (i : 4*b≥9*r) :
    Leaves r b 0 (40175000*r+full Piece.head 0 (deep r b)) (deep r b) := by
  unfold Shift at h
  simp only [deep,Leaves,full,Space]
  repeat' first | apply And.intro | omega

theorem deepMass (h : Shift r b) (i : b=7*r) :
    37*full Piece.tail 0 (deep r b)≤102000000*r := by
  unfold Shift at h
  simp only [deep,full];omega

end E612.Moor
