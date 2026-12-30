import OrielSmall
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

def F (r x : Int) := min (2742300*x+0*r) (min (2475000*x+288684*r) (min (2207700*x+609444*r) (min (1910700*x+1025244*r) (min (1801800*x+1199484*r) (min (1475100*x+1852884*r) (min (1237500*x+2446884*r) (min (762300*x+3872484*r) (min (603900*x+4403124*r) (min (455400*x+4997124*r) (min (198000*x+6155424*r) ((0*x+7145424*r))))))))))))

def speed (A B : Int) : Int :=
  if 100*A≤108*B then 277 else
  if 100*A≤120*B then 250 else
  if 100*A≤140*B then 223 else
  if 100*A≤160*B then 193 else
  if 100*A≤200*B then 182 else
  if 100*A≤250*B then 149 else
  if 100*A≤300*B then 125 else
  if 100*A≤335*B then 77 else
  if 100*A≤400*B then 61 else
  if 100*A≤450*B then 46 else
  if 100*A≤500*B then 20 else
  0


theorem boundBoth {x y z : Int} (h : z≤min x y) : z≤x ∧ z≤y := by omega
theorem bind {x y z : Int} (h : z=min x y) : z=x ∨ z=y := by omega
theorem ceiling (r x : Int) :
  F r x≤2742300*x+0*r ∧
  F r x≤2475000*x+288684*r ∧
  F r x≤2207700*x+609444*r ∧
  F r x≤1910700*x+1025244*r ∧
  F r x≤1801800*x+1199484*r ∧
  F r x≤1475100*x+1852884*r ∧
  F r x≤1237500*x+2446884*r ∧
  F r x≤762300*x+3872484*r ∧
  F r x≤603900*x+4403124*r ∧
  F r x≤455400*x+4997124*r ∧
  F r x≤198000*x+6155424*r ∧
  F r x≤0*x+7145424*r := by
  have k : F r x≤min (2742300*x+0*r) (min (2475000*x+288684*r) (min (2207700*x+609444*r) (min (1910700*x+1025244*r) (min (1801800*x+1199484*r) (min (1475100*x+1852884*r) (min (1237500*x+2446884*r) (min (762300*x+3872484*r) (min (603900*x+4403124*r) (min (455400*x+4997124*r) (min (198000*x+6155424*r) ((0*x+7145424*r)))))))))))) := Int.le_refl _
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
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,k⟩

theorem active (hr : 320≤r) (x : Int) :
    (F r x=2742300*x+0*r) ∨
    (F r x=2475000*x+288684*r ∧ 108*r<100*x) ∨
    (F r x=2207700*x+609444*r ∧ 120*r<100*x) ∨
    (F r x=1910700*x+1025244*r ∧ 140*r<100*x) ∨
    (F r x=1801800*x+1199484*r ∧ 160*r<100*x) ∨
    (F r x=1475100*x+1852884*r ∧ 200*r<100*x) ∨
    (F r x=1237500*x+2446884*r ∧ 250*r<100*x) ∨
    (F r x=762300*x+3872484*r ∧ 300*r<100*x) ∨
    (F r x=603900*x+4403124*r ∧ 335*r<100*x) ∨
    (F r x=455400*x+4997124*r ∧ 400*r<100*x) ∨
    (F r x=198000*x+6155424*r ∧ 450*r<100*x) ∨
    (F r x=0*x+7145424*r ∧ 500*r<100*x) := by
  have v : F r x=min (2742300*x+0*r) (min (2475000*x+288684*r) (min (2207700*x+609444*r) (min (1910700*x+1025244*r) (min (1801800*x+1199484*r) (min (1475100*x+1852884*r) (min (1237500*x+2446884*r) (min (762300*x+3872484*r) (min (603900*x+4403124*r) (min (455400*x+4997124*r) (min (198000*x+6155424*r) ((0*x+7145424*r)))))))))))) := rfl
  have u : F r x=2742300*x+0*r ∨ F r x=2475000*x+288684*r ∨ F r x=2207700*x+609444*r ∨ F r x=1910700*x+1025244*r ∨ F r x=1801800*x+1199484*r ∨ F r x=1475100*x+1852884*r ∨ F r x=1237500*x+2446884*r ∨ F r x=762300*x+3872484*r ∨ F r x=603900*x+4403124*r ∨ F r x=455400*x+4997124*r ∨ F r x=198000*x+6155424*r ∨ F r x=0*x+7145424*r := by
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
  by_cases e0 : F r x=2742300*x+0*r
  · exact .inl e0
  right
  by_cases e1 : F r x=2475000*x+288684*r
  · exact .inl ⟨e1,by omega⟩
  right
  by_cases e2 : F r x=2207700*x+609444*r
  · exact .inl ⟨e2,by omega⟩
  right
  by_cases e3 : F r x=1910700*x+1025244*r
  · exact .inl ⟨e3,by omega⟩
  right
  by_cases e4 : F r x=1801800*x+1199484*r
  · exact .inl ⟨e4,by omega⟩
  right
  by_cases e5 : F r x=1475100*x+1852884*r
  · exact .inl ⟨e5,by omega⟩
  right
  by_cases e6 : F r x=1237500*x+2446884*r
  · exact .inl ⟨e6,by omega⟩
  right
  by_cases e7 : F r x=762300*x+3872484*r
  · exact .inl ⟨e7,by omega⟩
  right
  by_cases e8 : F r x=603900*x+4403124*r
  · exact .inl ⟨e8,by omega⟩
  right
  by_cases e9 : F r x=455400*x+4997124*r
  · exact .inl ⟨e9,by omega⟩
  right
  by_cases e10 : F r x=198000*x+6155424*r
  · exact .inl ⟨e10,by omega⟩
  right
  constructor <;> omega

theorem incline (hr : 320≤r) (h : x≤y) :
    0≤F r y-F r x ∧ F r y-F r x≤2742300*(y-x) := by
  have mx:=ceiling r x; have my:=ceiling r y
  constructor
  · have :=active hr y;omega
  · have :=active hr x;omega
end E612.Oriel
