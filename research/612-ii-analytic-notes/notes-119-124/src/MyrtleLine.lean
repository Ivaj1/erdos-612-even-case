import MyrtleSmall
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

def F (r x : Int) := min (34650000*x+0*r) (min (32515560*x+533610*r) (min (30030000*x+1527834*r) (min (25271400*x+3907134*r) (min (23100000*x+5354734*r) (min (21677040*x+6777694*r) (min (18480000*x+10431454*r) (min (16826040*x+12636734*r) (min (15939000*x+13967294*r) (min (14386680*x+16628414*r) (min (10718400*x+23964974*r) (min (9240000*x+27513134*r) (min (6846840*x+33894894*r) (min (5775000*x+37324782*r) (min (3086160*x+46735722*r) (min (619080*x+56604042*r) (0*x+59575626*r))))))))))))))))

def speed (A B : Int) : Int :=
  if 420*A≤105*B then 3750 else
  if 420*A≤168*B then 3519 else
  if 420*A≤210*B then 3250 else
  if 420*A≤280*B then 2735 else
  if 420*A≤420*B then 2500 else
  if 420*A≤480*B then 2346 else
  if 420*A≤560*B then 2000 else
  if 420*A≤630*B then 1821 else
  if 420*A≤720*B then 1725 else
  if 420*A≤840*B then 1557 else
  if 420*A≤1008*B then 1160 else
  if 420*A≤1120*B then 1000 else
  if 420*A≤1344*B then 741 else
  if 420*A≤1470*B then 625 else
  if 420*A≤1680*B then 334 else
  if 420*A≤2016*B then 67 else
  0

theorem boundBoth {x y z : Int} (h : z≤min x y) : z≤x ∧ z≤y := by omega
theorem bind {x y z : Int} (h : z=min x y) : z=x ∨ z=y := by omega
theorem ceiling (r x : Int) :
  F r x≤34650000*x+0*r ∧
  F r x≤32515560*x+533610*r ∧
  F r x≤30030000*x+1527834*r ∧
  F r x≤25271400*x+3907134*r ∧
  F r x≤23100000*x+5354734*r ∧
  F r x≤21677040*x+6777694*r ∧
  F r x≤18480000*x+10431454*r ∧
  F r x≤16826040*x+12636734*r ∧
  F r x≤15939000*x+13967294*r ∧
  F r x≤14386680*x+16628414*r ∧
  F r x≤10718400*x+23964974*r ∧
  F r x≤9240000*x+27513134*r ∧
  F r x≤6846840*x+33894894*r ∧
  F r x≤5775000*x+37324782*r ∧
  F r x≤3086160*x+46735722*r ∧
  F r x≤619080*x+56604042*r ∧
  F r x≤0*x+59575626*r := by
  have k : F r x≤min (34650000*x+0*r) (min (32515560*x+533610*r) (min (30030000*x+1527834*r) (min (25271400*x+3907134*r) (min (23100000*x+5354734*r) (min (21677040*x+6777694*r) (min (18480000*x+10431454*r) (min (16826040*x+12636734*r) (min (15939000*x+13967294*r) (min (14386680*x+16628414*r) (min (10718400*x+23964974*r) (min (9240000*x+27513134*r) (min (6846840*x+33894894*r) (min (5775000*x+37324782*r) (min (3086160*x+46735722*r) (min (619080*x+56604042*r) (0*x+59575626*r)))))))))))))))) := Int.le_refl _
  obtain ⟨a0,k⟩:=boundBoth k
  obtain ⟨a1,k⟩:=boundBoth k
  obtain ⟨a2,k⟩:=boundBoth k
  obtain ⟨a3,k⟩:=boundBoth k
  obtain ⟨a4,k⟩:=boundBoth k
  obtain ⟨a5,k⟩:=boundBoth k
  obtain ⟨a6,k⟩:=boundBoth k
  obtain ⟨a7,k⟩:=boundBoth k
  obtain ⟨a8,k⟩:=boundBoth k
  obtain ⟨a9,k⟩:=boundBoth k
  obtain ⟨a10,k⟩:=boundBoth k
  obtain ⟨a11,k⟩:=boundBoth k
  obtain ⟨a12,k⟩:=boundBoth k
  obtain ⟨a13,k⟩:=boundBoth k
  obtain ⟨a14,k⟩:=boundBoth k
  obtain ⟨a15,k⟩:=boundBoth k
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,k⟩

theorem active (hr : 200≤r) (x : Int) :
    (F r x=34650000*x+0*r) ∨
    (F r x=32515560*x+533610*r ∧ 105*r<420*x) ∨
    (F r x=30030000*x+1527834*r ∧ 168*r<420*x) ∨
    (F r x=25271400*x+3907134*r ∧ 210*r<420*x) ∨
    (F r x=23100000*x+5354734*r ∧ 280*r<420*x) ∨
    (F r x=21677040*x+6777694*r ∧ 420*r<420*x) ∨
    (F r x=18480000*x+10431454*r ∧ 480*r<420*x) ∨
    (F r x=16826040*x+12636734*r ∧ 560*r<420*x) ∨
    (F r x=15939000*x+13967294*r ∧ 630*r<420*x) ∨
    (F r x=14386680*x+16628414*r ∧ 720*r<420*x) ∨
    (F r x=10718400*x+23964974*r ∧ 840*r<420*x) ∨
    (F r x=9240000*x+27513134*r ∧ 1008*r<420*x) ∨
    (F r x=6846840*x+33894894*r ∧ 1120*r<420*x) ∨
    (F r x=5775000*x+37324782*r ∧ 1344*r<420*x) ∨
    (F r x=3086160*x+46735722*r ∧ 1470*r<420*x) ∨
    (F r x=619080*x+56604042*r ∧ 1680*r<420*x) ∨
    (F r x=0*x+59575626*r ∧ 2016*r<420*x) := by
  have v : F r x=min (34650000*x+0*r) (min (32515560*x+533610*r) (min (30030000*x+1527834*r) (min (25271400*x+3907134*r) (min (23100000*x+5354734*r) (min (21677040*x+6777694*r) (min (18480000*x+10431454*r) (min (16826040*x+12636734*r) (min (15939000*x+13967294*r) (min (14386680*x+16628414*r) (min (10718400*x+23964974*r) (min (9240000*x+27513134*r) (min (6846840*x+33894894*r) (min (5775000*x+37324782*r) (min (3086160*x+46735722*r) (min (619080*x+56604042*r) (0*x+59575626*r)))))))))))))))) := rfl
  have u : F r x=34650000*x+0*r ∨ F r x=32515560*x+533610*r ∨ F r x=30030000*x+1527834*r ∨ F r x=25271400*x+3907134*r ∨ F r x=23100000*x+5354734*r ∨ F r x=21677040*x+6777694*r ∨ F r x=18480000*x+10431454*r ∨ F r x=16826040*x+12636734*r ∨ F r x=15939000*x+13967294*r ∨ F r x=14386680*x+16628414*r ∨ F r x=10718400*x+23964974*r ∨ F r x=9240000*x+27513134*r ∨ F r x=6846840*x+33894894*r ∨ F r x=5775000*x+37324782*r ∨ F r x=3086160*x+46735722*r ∨ F r x=619080*x+56604042*r ∨ F r x=0*x+59575626*r := by
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    rcases bind v with h|v
    · exact .inl h
    right
    exact v
  have := ceiling r x
  by_cases e0 : F r x=34650000*x+0*r
  · exact .inl e0
  right
  by_cases e1 : F r x=32515560*x+533610*r
  · exact .inl ⟨e1,by omega⟩
  right
  by_cases e2 : F r x=30030000*x+1527834*r
  · exact .inl ⟨e2,by omega⟩
  right
  by_cases e3 : F r x=25271400*x+3907134*r
  · exact .inl ⟨e3,by omega⟩
  right
  by_cases e4 : F r x=23100000*x+5354734*r
  · exact .inl ⟨e4,by omega⟩
  right
  by_cases e5 : F r x=21677040*x+6777694*r
  · exact .inl ⟨e5,by omega⟩
  right
  by_cases e6 : F r x=18480000*x+10431454*r
  · exact .inl ⟨e6,by omega⟩
  right
  by_cases e7 : F r x=16826040*x+12636734*r
  · exact .inl ⟨e7,by omega⟩
  right
  by_cases e8 : F r x=15939000*x+13967294*r
  · exact .inl ⟨e8,by omega⟩
  right
  by_cases e9 : F r x=14386680*x+16628414*r
  · exact .inl ⟨e9,by omega⟩
  right
  by_cases e10 : F r x=10718400*x+23964974*r
  · exact .inl ⟨e10,by omega⟩
  right
  by_cases e11 : F r x=9240000*x+27513134*r
  · exact .inl ⟨e11,by omega⟩
  right
  by_cases e12 : F r x=6846840*x+33894894*r
  · exact .inl ⟨e12,by omega⟩
  right
  by_cases e13 : F r x=5775000*x+37324782*r
  · exact .inl ⟨e13,by omega⟩
  right
  by_cases e14 : F r x=3086160*x+46735722*r
  · exact .inl ⟨e14,by omega⟩
  right
  by_cases e15 : F r x=619080*x+56604042*r
  · exact .inl ⟨e15,by omega⟩
  right
  constructor <;> omega

theorem incline (hr : 200≤r) (h : x≤y) :
    0≤F r y-F r x ∧ F r y-F r x≤34650000*(y-x) := by
  have mx:=ceiling r x; have my:=ceiling r y
  constructor
  · have :=active hr y;omega
  · have :=active hr x;omega
end E612.Myrtle
