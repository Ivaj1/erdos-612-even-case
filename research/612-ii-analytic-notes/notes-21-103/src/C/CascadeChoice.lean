import CascadeCuts
namespace E612.Lane.Cascade
open Large
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W A : Int}

private theorem assemble0 (r : Int)
    (z1 e1 f1 : Int)
    (z2 e2 f2 : Int)
    (z3 e3 f3 : Int)
    (z4 e4 f4 : Int)
    (z5 e5 f5 : Int)
    (z6 e6 f6 : Int)
    (z7 e7 f7 : Int)
    (z8 e8 f8 : Int)
    (z9 e9 f9 : Int)
    (z10 e10 f10 : Int)
    (z11 e11 f11 : Int)
    (z12 e12 f12 : Int)
    (z13 e13 f13 : Int)
    (z14 e14 f14 : Int)
    (z15 e15 f15 : Int)
    (z16 e16 f16 : Int)
    (z17 e17 f17 : Int)
    (z18 e18 f18 : Int)
    (z19 e19 f19 : Int)
    (z20 e20 f20 : Int)
    (v1 : -50000≤e1 ∧ e1≤50000 ∧ -25≤f1 ∧ f1≤25 ∧ 5000000*z1=((32482*(r-500)+16406500)*50+75*e2-6*e9+16*e12+6*e15+9*e18+26*e19+36*e20)+50*e1+f1)
    (v2 : -50000≤e2 ∧ e2≤50000 ∧ -25≤f2 ∧ f2≤25 ∧ 5000000*z2=((28363*(r-500)+14235000)*50+50*e3-6*e9+7*e11+17*e12+6*e15+10*e18+29*e19+44*e20)+50*e2+f2)
    (v3 : -50000≤e3 ∧ e3≤50000 ∧ -25≤f3 ∧ f3≤25 ∧ 5000000*z3=((38024*(r-500)+18910000)*50-17*e4+40*e5+6*e11+14*e12+8*e18+23*e19+26*e20)+50*e3+f3)
    (v4 : -50000≤e4 ∧ e4≤50000 ∧ -25≤f4 ∧ f4≤25 ∧ 5000000*z4=((44215*(r-500)+21643500)*50+62*e5-8*e9+6*e10+9*e11+22*e12+8*e15+12*e18+36*e19+68*e20)+50*e4+f4)
    (v5 : -50000≤e5 ∧ e5≤50000 ∧ -25≤f5 ∧ f5≤25 ∧ 5000000*z5=((51104*(r-500)+25294500)*50-30*e6-5*e8-5*e9-8*e10+16*e11+46*e12+14*e13+6*e18+48*e19+68*e20)+50*e5+f5)
    (v6 : -50000≤e6 ∧ e6≤50000 ∧ -25≤f6 ∧ f6≤25 ∧ 5000000*z6=((56493*(r-500)+28042500)*50-7*e8-13*e10+18*e11+55*e12+18*e13+4*e18+53*e19+68*e20)+50*e6+f6)
    (v7 : -50000≤e7 ∧ e7≤50000 ∧ -25≤f7 ∧ f7≤25 ∧ 5000000*z7=((57917*(r-500)+28751500)*50-7*e8+18*e11+55*e12+19*e13+53*e19+68*e20)+50*e7+f7)
    (v8 : -50000≤e8 ∧ e8≤50000 ∧ -25≤f8 ∧ f8≤25 ∧ 5000000*z8=((62820*(r-500)+31286500)*50-6*e9+13*e11+37*e12+9*e13+6*e15+8*e18+43*e19+68*e20)+50*e8+f8)
    (v9 : -50000≤e9 ∧ e9≤50000 ∧ -25≤f9 ∧ f9≤25 ∧ 5000000*z9=((65584*(r-500)+32602500)*50+17*e11+49*e12+16*e13+4*e15+50*e19+68*e20)+50*e9+f9)
    (v10 : -50000≤e10 ∧ e10≤50000 ∧ -25≤f10 ∧ f10≤25 ∧ 5000000*z10=((66161*(r-500)+32947000)*50+13*e11+35*e12+8*e13+6*e15+9*e18+42*e19+68*e20)+50*e10+f10)
    (v11 : -50000≤e11 ∧ e11≤50000 ∧ -25≤f11 ∧ f11≤25 ∧ 5000000*z11=((67379*(r-500)+33681000)*50+158*e12+10*e13+8*e18+44*e19+68*e20)+50*e11+f11)
    (v12 : -50000≤e12 ∧ e12≤50000 ∧ -25≤f12 ∧ f12≤25 ∧ 5000000*z12=((67049*(r-500)+33372000)*50+15*e13+4*e15+5*e18+49*e19+68*e20)+50*e12+f12)
    (v13 : -50000≤e13 ∧ e13≤50000 ∧ -25≤f13 ∧ f13≤25 ∧ 5000000*z13=((72922*(r-500)+36067000)*50+50*e14-128*e18+50*e19+68*e20)+50*e13+f13)
    (v14 : -50000≤e14 ∧ e14≤50000 ∧ -25≤f14 ∧ f14≤25 ∧ 5000000*z14=((75462*(r-500)+37603000)*50+6*e15+31*e18+41*e19+68*e20)+50*e14+f14)
    (v15 : -50000≤e15 ∧ e15≤50000 ∧ -25≤f15 ∧ f15≤25 ∧ 5000000*z15=((79441*(r-500)+39670000)*50+50*e16+50*e17+47*e18+41*e19+68*e20)+50*e15+f15)
    (v16 : -50000≤e16 ∧ e16≤50000 ∧ -25≤f16 ∧ f16≤25 ∧ 5000000*z16=((78050*(r-500)+38664500)*50+216*e18+47*e19+68*e20)+50*e16+f16)
    (v17 : -50000≤e17 ∧ e17≤50000 ∧ -25≤f17 ∧ f17≤25 ∧ 5000000*z17=((82240*(r-500)+40909000)*50+54*e18+47*e19+68*e20)+50*e17+f17)
    (v18 : -50000≤e18 ∧ e18≤50000 ∧ -25≤f18 ∧ f18≤25 ∧ 5000000*z18=((82846*(r-500)+41250500)*50+44*e19+68*e20)+50*e18+f18)
    (v19 : -50000≤e19 ∧ e19≤50000 ∧ -25≤f19 ∧ f19≤25 ∧ 5000000*z19=((70941*(r-500)+35276000)*50+68*e20)+50*e19+f19)
    (v20 : -50000≤e20 ∧ e20≤50000 ∧ -25≤f20 ∧ f20≤25 ∧ 5000000*z20=((668*(r-500)+647000)*50)+50*e20+f20) :
    ∃ c : Cuts, ∃ H a : Int, Near r c ∧ 1≤H ∧ H≤6 ∧ 16*a=11*(3*r-1)+1-3*H-2*D c := by
  obtain ⟨l,H,a,lo,hi,h,u,k⟩:=residue (11*(3*r-1)+1-2*(2*z20-4*z2+3*z1+4*z3+z4-5*z5-4*z6-z8-3*z9-z10-3*z12+7*z11-4*z19+4*z13-4*z14-3*z16+3*z15-3*z17+30*z18))
  refine ⟨⟨z20,z2,z1,z3,z4+l,z5,z6,z7,z8,z9,z10,z12,z11,z19,z13,z14,z16,z15,z17,z18,e1,f1,e2,f2,e3,f3,e4,f4,e5,f5,e6,f6,e7,f7,e8,f8,e9,f9,e10,f10,e11,f11,e12,f12,e13,f13,e14,f14,e15,f15,e16,f16,e17,f17,e18,f18,e19,f19,e20,f20,l⟩,H,a,?_,h,u,?_⟩
  · have v4a : 5000000*(z4+l-l)=((44215*(r-500)+21643500)*50+62*e5-8*e9+6*e10+9*e11+22*e12+8*e15+12*e18+36*e19+68*e20)+50*e4+f4 := by rw [Int.add_sub_cancel];exact v4.2.2.2.2
    exact And.intro lo (And.intro hi (And.intro v1.1 (And.intro v1.2.1 (And.intro v1.2.2.1 (And.intro v1.2.2.2.1 (And.intro v1.2.2.2.2 (And.intro v2.1 (And.intro v2.2.1 (And.intro v2.2.2.1 (And.intro v2.2.2.2.1 (And.intro v2.2.2.2.2 (And.intro v3.1 (And.intro v3.2.1 (And.intro v3.2.2.1 (And.intro v3.2.2.2.1 (And.intro v3.2.2.2.2 (And.intro v4.1 (And.intro v4.2.1 (And.intro v4.2.2.1 (And.intro v4.2.2.2.1 (And.intro v4a (And.intro v5.1 (And.intro v5.2.1 (And.intro v5.2.2.1 (And.intro v5.2.2.2.1 (And.intro v5.2.2.2.2 (And.intro v6.1 (And.intro v6.2.1 (And.intro v6.2.2.1 (And.intro v6.2.2.2.1 (And.intro v6.2.2.2.2 (And.intro v7.1 (And.intro v7.2.1 (And.intro v7.2.2.1 (And.intro v7.2.2.2.1 (And.intro v7.2.2.2.2 (And.intro v8.1 (And.intro v8.2.1 (And.intro v8.2.2.1 (And.intro v8.2.2.2.1 (And.intro v8.2.2.2.2 (And.intro v9.1 (And.intro v9.2.1 (And.intro v9.2.2.1 (And.intro v9.2.2.2.1 (And.intro v9.2.2.2.2 (And.intro v10.1 (And.intro v10.2.1 (And.intro v10.2.2.1 (And.intro v10.2.2.2.1 (And.intro v10.2.2.2.2 (And.intro v11.1 (And.intro v11.2.1 (And.intro v11.2.2.1 (And.intro v11.2.2.2.1 (And.intro v11.2.2.2.2 (And.intro v12.1 (And.intro v12.2.1 (And.intro v12.2.2.1 (And.intro v12.2.2.2.1 (And.intro v12.2.2.2.2 (And.intro v13.1 (And.intro v13.2.1 (And.intro v13.2.2.1 (And.intro v13.2.2.2.1 (And.intro v13.2.2.2.2 (And.intro v14.1 (And.intro v14.2.1 (And.intro v14.2.2.1 (And.intro v14.2.2.2.1 (And.intro v14.2.2.2.2 (And.intro v15.1 (And.intro v15.2.1 (And.intro v15.2.2.1 (And.intro v15.2.2.2.1 (And.intro v15.2.2.2.2 (And.intro v16.1 (And.intro v16.2.1 (And.intro v16.2.2.1 (And.intro v16.2.2.2.1 (And.intro v16.2.2.2.2 (And.intro v17.1 (And.intro v17.2.1 (And.intro v17.2.2.1 (And.intro v17.2.2.2.1 (And.intro v17.2.2.2.2 (And.intro v18.1 (And.intro v18.2.1 (And.intro v18.2.2.1 (And.intro v18.2.2.2.1 (And.intro v18.2.2.2.2 (And.intro v19.1 (And.intro v19.2.1 (And.intro v19.2.2.1 (And.intro v19.2.2.2.1 (And.intro v19.2.2.2.2 (And.intro v20.1 (And.intro v20.2.1 (And.intro v20.2.2.1 (And.intro v20.2.2.2.1 (v20.2.2.2.2)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  clear v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
  change 16*a = 11*(3*r-1)+1-3*H-2*(2*z20-4*z2+3*z1+4*z3+(z4+l)-5*z5-4*z6-z8-3*z9-z10-3*z12+7*z11-4*z19+4*z13-4*z14-3*z16+3*z15-3*z17+30*z18)
  omega

private theorem assemble5 (r : Int)
    (z6 e6 f6 : Int)
    (z7 e7 f7 : Int)
    (z8 e8 f8 : Int)
    (z9 e9 f9 : Int)
    (z10 e10 f10 : Int)
    (z11 e11 f11 : Int)
    (z12 e12 f12 : Int)
    (z13 e13 f13 : Int)
    (z14 e14 f14 : Int)
    (z15 e15 f15 : Int)
    (z16 e16 f16 : Int)
    (z17 e17 f17 : Int)
    (z18 e18 f18 : Int)
    (z19 e19 f19 : Int)
    (z20 e20 f20 : Int)
    (v6 : -50000≤e6 ∧ e6≤50000 ∧ -25≤f6 ∧ f6≤25 ∧ 5000000*z6=((56493*(r-500)+28042500)*50-7*e8-13*e10+18*e11+55*e12+18*e13+4*e18+53*e19+68*e20)+50*e6+f6)
    (v7 : -50000≤e7 ∧ e7≤50000 ∧ -25≤f7 ∧ f7≤25 ∧ 5000000*z7=((57917*(r-500)+28751500)*50-7*e8+18*e11+55*e12+19*e13+53*e19+68*e20)+50*e7+f7)
    (v8 : -50000≤e8 ∧ e8≤50000 ∧ -25≤f8 ∧ f8≤25 ∧ 5000000*z8=((62820*(r-500)+31286500)*50-6*e9+13*e11+37*e12+9*e13+6*e15+8*e18+43*e19+68*e20)+50*e8+f8)
    (v9 : -50000≤e9 ∧ e9≤50000 ∧ -25≤f9 ∧ f9≤25 ∧ 5000000*z9=((65584*(r-500)+32602500)*50+17*e11+49*e12+16*e13+4*e15+50*e19+68*e20)+50*e9+f9)
    (v10 : -50000≤e10 ∧ e10≤50000 ∧ -25≤f10 ∧ f10≤25 ∧ 5000000*z10=((66161*(r-500)+32947000)*50+13*e11+35*e12+8*e13+6*e15+9*e18+42*e19+68*e20)+50*e10+f10)
    (v11 : -50000≤e11 ∧ e11≤50000 ∧ -25≤f11 ∧ f11≤25 ∧ 5000000*z11=((67379*(r-500)+33681000)*50+158*e12+10*e13+8*e18+44*e19+68*e20)+50*e11+f11)
    (v12 : -50000≤e12 ∧ e12≤50000 ∧ -25≤f12 ∧ f12≤25 ∧ 5000000*z12=((67049*(r-500)+33372000)*50+15*e13+4*e15+5*e18+49*e19+68*e20)+50*e12+f12)
    (v13 : -50000≤e13 ∧ e13≤50000 ∧ -25≤f13 ∧ f13≤25 ∧ 5000000*z13=((72922*(r-500)+36067000)*50+50*e14-128*e18+50*e19+68*e20)+50*e13+f13)
    (v14 : -50000≤e14 ∧ e14≤50000 ∧ -25≤f14 ∧ f14≤25 ∧ 5000000*z14=((75462*(r-500)+37603000)*50+6*e15+31*e18+41*e19+68*e20)+50*e14+f14)
    (v15 : -50000≤e15 ∧ e15≤50000 ∧ -25≤f15 ∧ f15≤25 ∧ 5000000*z15=((79441*(r-500)+39670000)*50+50*e16+50*e17+47*e18+41*e19+68*e20)+50*e15+f15)
    (v16 : -50000≤e16 ∧ e16≤50000 ∧ -25≤f16 ∧ f16≤25 ∧ 5000000*z16=((78050*(r-500)+38664500)*50+216*e18+47*e19+68*e20)+50*e16+f16)
    (v17 : -50000≤e17 ∧ e17≤50000 ∧ -25≤f17 ∧ f17≤25 ∧ 5000000*z17=((82240*(r-500)+40909000)*50+54*e18+47*e19+68*e20)+50*e17+f17)
    (v18 : -50000≤e18 ∧ e18≤50000 ∧ -25≤f18 ∧ f18≤25 ∧ 5000000*z18=((82846*(r-500)+41250500)*50+44*e19+68*e20)+50*e18+f18)
    (v19 : -50000≤e19 ∧ e19≤50000 ∧ -25≤f19 ∧ f19≤25 ∧ 5000000*z19=((70941*(r-500)+35276000)*50+68*e20)+50*e19+f19)
    (v20 : -50000≤e20 ∧ e20≤50000 ∧ -25≤f20 ∧ f20≤25 ∧ 5000000*z20=((668*(r-500)+647000)*50)+50*e20+f20) :
    ∃ c : Cuts, ∃ H a : Int, Near r c ∧ 1≤H ∧ H≤6 ∧ 16*a=11*(3*r-1)+1-3*H-2*D c := by
  refine Exists.elim (rounded ((51104*(r-500)+25294500)*50-30*e6-5*e8-5*e9-8*e10+16*e11+46*e12+14*e13+6*e18+48*e19+68*e20)) fun z5 va => Exists.elim va fun e5 vb => Exists.elim vb fun f5 v5 => ?_
  refine Exists.elim (rounded ((44215*(r-500)+21643500)*50+62*e5-8*e9+6*e10+9*e11+22*e12+8*e15+12*e18+36*e19+68*e20)) fun z4 va => Exists.elim va fun e4 vb => Exists.elim vb fun f4 v4 => ?_
  refine Exists.elim (rounded ((38024*(r-500)+18910000)*50-17*e4+40*e5+6*e11+14*e12+8*e18+23*e19+26*e20)) fun z3 va => Exists.elim va fun e3 vb => Exists.elim vb fun f3 v3 => ?_
  refine Exists.elim (rounded ((28363*(r-500)+14235000)*50+50*e3-6*e9+7*e11+17*e12+6*e15+10*e18+29*e19+44*e20)) fun z2 va => Exists.elim va fun e2 vb => Exists.elim vb fun f2 v2 => ?_
  refine Exists.elim (rounded ((32482*(r-500)+16406500)*50+75*e2-6*e9+16*e12+6*e15+9*e18+26*e19+36*e20)) fun z1 va => Exists.elim va fun e1 vb => Exists.elim vb fun f1 v1 => ?_
  exact assemble0 r z1 e1 f1 z2 e2 f2 z3 e3 f3 z4 e4 f4 z5 e5 f5 z6 e6 f6 z7 e7 f7 z8 e8 f8 z9 e9 f9 z10 e10 f10 z11 e11 f11 z12 e12 f12 z13 e13 f13 z14 e14 f14 z15 e15 f15 z16 e16 f16 z17 e17 f17 z18 e18 f18 z19 e19 f19 z20 e20 f20 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem assemble10 (r : Int)
    (z11 e11 f11 : Int)
    (z12 e12 f12 : Int)
    (z13 e13 f13 : Int)
    (z14 e14 f14 : Int)
    (z15 e15 f15 : Int)
    (z16 e16 f16 : Int)
    (z17 e17 f17 : Int)
    (z18 e18 f18 : Int)
    (z19 e19 f19 : Int)
    (z20 e20 f20 : Int)
    (v11 : -50000≤e11 ∧ e11≤50000 ∧ -25≤f11 ∧ f11≤25 ∧ 5000000*z11=((67379*(r-500)+33681000)*50+158*e12+10*e13+8*e18+44*e19+68*e20)+50*e11+f11)
    (v12 : -50000≤e12 ∧ e12≤50000 ∧ -25≤f12 ∧ f12≤25 ∧ 5000000*z12=((67049*(r-500)+33372000)*50+15*e13+4*e15+5*e18+49*e19+68*e20)+50*e12+f12)
    (v13 : -50000≤e13 ∧ e13≤50000 ∧ -25≤f13 ∧ f13≤25 ∧ 5000000*z13=((72922*(r-500)+36067000)*50+50*e14-128*e18+50*e19+68*e20)+50*e13+f13)
    (v14 : -50000≤e14 ∧ e14≤50000 ∧ -25≤f14 ∧ f14≤25 ∧ 5000000*z14=((75462*(r-500)+37603000)*50+6*e15+31*e18+41*e19+68*e20)+50*e14+f14)
    (v15 : -50000≤e15 ∧ e15≤50000 ∧ -25≤f15 ∧ f15≤25 ∧ 5000000*z15=((79441*(r-500)+39670000)*50+50*e16+50*e17+47*e18+41*e19+68*e20)+50*e15+f15)
    (v16 : -50000≤e16 ∧ e16≤50000 ∧ -25≤f16 ∧ f16≤25 ∧ 5000000*z16=((78050*(r-500)+38664500)*50+216*e18+47*e19+68*e20)+50*e16+f16)
    (v17 : -50000≤e17 ∧ e17≤50000 ∧ -25≤f17 ∧ f17≤25 ∧ 5000000*z17=((82240*(r-500)+40909000)*50+54*e18+47*e19+68*e20)+50*e17+f17)
    (v18 : -50000≤e18 ∧ e18≤50000 ∧ -25≤f18 ∧ f18≤25 ∧ 5000000*z18=((82846*(r-500)+41250500)*50+44*e19+68*e20)+50*e18+f18)
    (v19 : -50000≤e19 ∧ e19≤50000 ∧ -25≤f19 ∧ f19≤25 ∧ 5000000*z19=((70941*(r-500)+35276000)*50+68*e20)+50*e19+f19)
    (v20 : -50000≤e20 ∧ e20≤50000 ∧ -25≤f20 ∧ f20≤25 ∧ 5000000*z20=((668*(r-500)+647000)*50)+50*e20+f20) :
    ∃ c : Cuts, ∃ H a : Int, Near r c ∧ 1≤H ∧ H≤6 ∧ 16*a=11*(3*r-1)+1-3*H-2*D c := by
  refine Exists.elim (rounded ((66161*(r-500)+32947000)*50+13*e11+35*e12+8*e13+6*e15+9*e18+42*e19+68*e20)) fun z10 va => Exists.elim va fun e10 vb => Exists.elim vb fun f10 v10 => ?_
  refine Exists.elim (rounded ((65584*(r-500)+32602500)*50+17*e11+49*e12+16*e13+4*e15+50*e19+68*e20)) fun z9 va => Exists.elim va fun e9 vb => Exists.elim vb fun f9 v9 => ?_
  refine Exists.elim (rounded ((62820*(r-500)+31286500)*50-6*e9+13*e11+37*e12+9*e13+6*e15+8*e18+43*e19+68*e20)) fun z8 va => Exists.elim va fun e8 vb => Exists.elim vb fun f8 v8 => ?_
  refine Exists.elim (rounded ((57917*(r-500)+28751500)*50-7*e8+18*e11+55*e12+19*e13+53*e19+68*e20)) fun z7 va => Exists.elim va fun e7 vb => Exists.elim vb fun f7 v7 => ?_
  refine Exists.elim (rounded ((56493*(r-500)+28042500)*50-7*e8-13*e10+18*e11+55*e12+18*e13+4*e18+53*e19+68*e20)) fun z6 va => Exists.elim va fun e6 vb => Exists.elim vb fun f6 v6 => ?_
  exact assemble5 r z6 e6 f6 z7 e7 f7 z8 e8 f8 z9 e9 f9 z10 e10 f10 z11 e11 f11 z12 e12 f12 z13 e13 f13 z14 e14 f14 z15 e15 f15 z16 e16 f16 z17 e17 f17 z18 e18 f18 z19 e19 f19 z20 e20 f20 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem assemble15 (r : Int)
    (z16 e16 f16 : Int)
    (z17 e17 f17 : Int)
    (z18 e18 f18 : Int)
    (z19 e19 f19 : Int)
    (z20 e20 f20 : Int)
    (v16 : -50000≤e16 ∧ e16≤50000 ∧ -25≤f16 ∧ f16≤25 ∧ 5000000*z16=((78050*(r-500)+38664500)*50+216*e18+47*e19+68*e20)+50*e16+f16)
    (v17 : -50000≤e17 ∧ e17≤50000 ∧ -25≤f17 ∧ f17≤25 ∧ 5000000*z17=((82240*(r-500)+40909000)*50+54*e18+47*e19+68*e20)+50*e17+f17)
    (v18 : -50000≤e18 ∧ e18≤50000 ∧ -25≤f18 ∧ f18≤25 ∧ 5000000*z18=((82846*(r-500)+41250500)*50+44*e19+68*e20)+50*e18+f18)
    (v19 : -50000≤e19 ∧ e19≤50000 ∧ -25≤f19 ∧ f19≤25 ∧ 5000000*z19=((70941*(r-500)+35276000)*50+68*e20)+50*e19+f19)
    (v20 : -50000≤e20 ∧ e20≤50000 ∧ -25≤f20 ∧ f20≤25 ∧ 5000000*z20=((668*(r-500)+647000)*50)+50*e20+f20) :
    ∃ c : Cuts, ∃ H a : Int, Near r c ∧ 1≤H ∧ H≤6 ∧ 16*a=11*(3*r-1)+1-3*H-2*D c := by
  refine Exists.elim (rounded ((79441*(r-500)+39670000)*50+50*e16+50*e17+47*e18+41*e19+68*e20)) fun z15 va => Exists.elim va fun e15 vb => Exists.elim vb fun f15 v15 => ?_
  refine Exists.elim (rounded ((75462*(r-500)+37603000)*50+6*e15+31*e18+41*e19+68*e20)) fun z14 va => Exists.elim va fun e14 vb => Exists.elim vb fun f14 v14 => ?_
  refine Exists.elim (rounded ((72922*(r-500)+36067000)*50+50*e14-128*e18+50*e19+68*e20)) fun z13 va => Exists.elim va fun e13 vb => Exists.elim vb fun f13 v13 => ?_
  refine Exists.elim (rounded ((67049*(r-500)+33372000)*50+15*e13+4*e15+5*e18+49*e19+68*e20)) fun z12 va => Exists.elim va fun e12 vb => Exists.elim vb fun f12 v12 => ?_
  refine Exists.elim (rounded ((67379*(r-500)+33681000)*50+158*e12+10*e13+8*e18+44*e19+68*e20)) fun z11 va => Exists.elim va fun e11 vb => Exists.elim vb fun f11 v11 => ?_
  exact assemble10 r z11 e11 f11 z12 e12 f12 z13 e13 f13 z14 e14 f14 z15 e15 f15 z16 e16 f16 z17 e17 f17 z18 e18 f18 z19 e19 f19 z20 e20 f20 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

theorem choose (r : Int) :
    ∃ c : Cuts, ∃ H a : Int, Near r c ∧ 1≤H ∧ H≤6 ∧ 16*a=11*(3*r-1)+1-3*H-2*D c := by
  refine Exists.elim (rounded ((668*(r-500)+647000)*50)) fun z20 va => Exists.elim va fun e20 vb => Exists.elim vb fun f20 v20 => ?_
  refine Exists.elim (rounded ((70941*(r-500)+35276000)*50+68*e20)) fun z19 va => Exists.elim va fun e19 vb => Exists.elim vb fun f19 v19 => ?_
  refine Exists.elim (rounded ((82846*(r-500)+41250500)*50+44*e19+68*e20)) fun z18 va => Exists.elim va fun e18 vb => Exists.elim vb fun f18 v18 => ?_
  refine Exists.elim (rounded ((82240*(r-500)+40909000)*50+54*e18+47*e19+68*e20)) fun z17 va => Exists.elim va fun e17 vb => Exists.elim vb fun f17 v17 => ?_
  refine Exists.elim (rounded ((78050*(r-500)+38664500)*50+216*e18+47*e19+68*e20)) fun z16 va => Exists.elim va fun e16 vb => Exists.elim vb fun f16 v16 => ?_
  exact assemble15 r z16 e16 f16 z17 e17 f17 z18 e18 f18 z19 e19 f19 z20 e20 f20 v16 v17 v18 v19 v20

end E612.Lane.Cascade
