import HexCurve
namespace E612.Hex
set_option maxHeartbeats 18000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem firstCurveGains (hr : 16≤r) (h : R≤x) :
    0≤firstCurve r x-firstCurve r R ∧
    (4*x≤r-2 → 232792560*(x-R)≤firstCurve r x-firstCurve r R) ∧
    (2*x≤r-2 → (min (232792560*(x-R)) (232792560*(x-R)-62486424*x+15621606*r-31243212))≤firstCurve r x-firstCurve r R) ∧
    (2*x≤r-2 → 170306136*(x-R)≤firstCurve r x-firstCurve r R) ∧
    (3*x≤2*r-4 → (min (170306136*(x-R)) (170306136*(x-R)-22666644*x+11333322*r-22666644))≤firstCurve r x-firstCurve r R) ∧
    (3*x≤4*r-8 → (min (min (170306136*(x-R)) (170306136*(x-R)-22666644*x+11333322*r-22666644)) (170306136*(x-R)-62198136*x+37687650*r-75375300))≤firstCurve r x-firstCurve r R) ∧
    (3*x≤2*r-4 → 147639492*(x-R)≤firstCurve r x-firstCurve r R) ∧
    (3*x≤4*r-8 → (min (147639492*(x-R)) (147639492*(x-R)-39531492*x+26354328*r-52708656))≤firstCurve r x-firstCurve r R) ∧
    (3*x≤4*r-8 → 108108000*(x-R)≤firstCurve r x-firstCurve r R) ∧
    (x≤2*r-4 → (min (108108000*(x-R)) (108108000*(x-R)-36036000*x+48048000*r-96096000))≤firstCurve r x-firstCurve r R) ∧
    (x≤2*r-4 → 72072000*(x-R)≤firstCurve r x-firstCurve r R) ∧
    (2*x≤5*r-10 → (min (72072000*(x-R)) (72072000*(x-R)-33783750*x+67567500*r-135135000))≤firstCurve r x-firstCurve r R) ∧
    (2*x≤5*r-10 → 38288250*(x-R)≤firstCurve r x-firstCurve r R) ∧
    (3*x≤10*r-20 → (min (38288250*(x-R)) (38288250*(x-R)-29279250*x+73198125*r-146396250))≤firstCurve r x-firstCurve r R) ∧
    (3*x≤10*r-20 → 9009000*(x-R)≤firstCurve r x-firstCurve r R) ∧
    ((min (9009000*(x-R)) (9009000*(x-R)-9009000*x+30030000*r-60060000))≤firstCurve r x-firstCurve r R) := by
  unfold firstCurve;grind (branches := 15000)

theorem lastCurveGains (hr : 16≤r) (h : R≤x) :
    0≤lastCurve r x-lastCurve r R ∧
    (4*x≤r-2 → 204204000*(x-R)≤lastCurve r x-lastCurve r R) ∧
    (2*x≤r-2 → (min (204204000*(x-R)) (204204000*(x-R)-11668800*x+2917200*r-5834400))≤lastCurve r x-lastCurve r R) ∧
    (2*x≤r-2 → 192535200*(x-R)≤lastCurve r x-lastCurve r R) ∧
    (3*x≤2*r-4 → (min (192535200*(x-R)) (192535200*(x-R)-23337600*x+11668800*r-23337600))≤lastCurve r x-lastCurve r R) ∧
    (3*x≤2*r-4 → 169197600*(x-R)≤lastCurve r x-lastCurve r R) ∧
    (3*x≤4*r-8 → (min (169197600*(x-R)) (169197600*(x-R)-46675200*x+31116800*r-62233600))≤lastCurve r x-lastCurve r R) ∧
    (3*x≤4*r-8 → 122522400*(x-R)≤lastCurve r x-lastCurve r R) ∧
    (5*x≤8*r-10 → (min (122522400*(x-R)) (122522400*(x-R)-35006400*x+46675200*r-93350400))≤lastCurve r x-lastCurve r R) ∧
    (5*x≤8*r-10 → 87516000*(x-R)≤lastCurve r x-lastCurve r R) ∧
    (x≤2*r-4 → (min (87516000*(x-R)) (87516000*(x-R)-26254800*x+42007680*r-52509600))≤lastCurve r x-lastCurve r R) ∧
    (x≤2*r-4 → 61261200*(x-R)≤lastCurve r x-lastCurve r R) ∧
    (2*x≤5*r-10 → (min (61261200*(x-R)) (61261200*(x-R)-22972950*x+45945900*r-91891800))≤lastCurve r x-lastCurve r R) ∧
    (2*x≤5*r-10 → 38288250*(x-R)≤lastCurve r x-lastCurve r R) ∧
    (3*x≤8*r-16 → (min (38288250*(x-R)) (38288250*(x-R)-3281850*x+8204625*r-16409250))≤lastCurve r x-lastCurve r R) ∧
    (3*x≤8*r-16 → 35006400*(x-R)≤lastCurve r x-lastCurve r R) ∧
    ((min (35006400*(x-R)) (35006400*(x-R)-35006400*x+93350400*r-186700800))≤lastCurve r x-lastCurve r R) := by
  unfold lastCurve;grind (branches := 15000)
end E612.Hex
