import LaneJoin
namespace E612.Lane.Cascade
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W A : Int}

structure Cuts where
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c10 : Int
  c11 : Int
  c12 : Int
  c13 : Int
  c14 : Int
  c15 : Int
  c16 : Int
  c17 : Int
  c18 : Int
  c19 : Int
  c20 : Int
  e1 : Int
  f1 : Int
  e2 : Int
  f2 : Int
  e3 : Int
  f3 : Int
  e4 : Int
  f4 : Int
  e5 : Int
  f5 : Int
  e6 : Int
  f6 : Int
  e7 : Int
  f7 : Int
  e8 : Int
  f8 : Int
  e9 : Int
  f9 : Int
  e10 : Int
  f10 : Int
  e11 : Int
  f11 : Int
  e12 : Int
  f12 : Int
  e13 : Int
  f13 : Int
  e14 : Int
  f14 : Int
  e15 : Int
  f15 : Int
  e16 : Int
  f16 : Int
  e17 : Int
  f17 : Int
  e18 : Int
  f18 : Int
  e19 : Int
  f19 : Int
  e20 : Int
  f20 : Int
  h5 : Int

def D (c : Cuts) := 2*c.c1-4*c.c2+3*c.c3+4*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def gain (c : Cuts) := -c.c1-c.c2+c.c4+c.c5-2*c.c6-c.c7-c.c9-c.c11+c.c13-c.c14+c.c15-c.c16+3*c.c20

def Near (r : Int) (c : Cuts) : Prop :=
  -1≤c.h5 ∧ c.h5≤1 ∧
  -50000≤c.e1 ∧ c.e1≤50000 ∧ -25≤c.f1 ∧ c.f1≤25 ∧
  5000000*c.c3=(32482*(r-500)+16406500)*50+75*c.e2-6*c.e9+16*c.e12+6*c.e15+9*c.e18+26*c.e19+36*c.e20+50*c.e1+c.f1 ∧
  -50000≤c.e2 ∧ c.e2≤50000 ∧ -25≤c.f2 ∧ c.f2≤25 ∧
  5000000*c.c2=(28363*(r-500)+14235000)*50+50*c.e3-6*c.e9+7*c.e11+17*c.e12+6*c.e15+10*c.e18+29*c.e19+44*c.e20+50*c.e2+c.f2 ∧
  -50000≤c.e3 ∧ c.e3≤50000 ∧ -25≤c.f3 ∧ c.f3≤25 ∧
  5000000*c.c4=(38024*(r-500)+18910000)*50-17*c.e4+40*c.e5+6*c.e11+14*c.e12+8*c.e18+23*c.e19+26*c.e20+50*c.e3+c.f3 ∧
  -50000≤c.e4 ∧ c.e4≤50000 ∧ -25≤c.f4 ∧ c.f4≤25 ∧
  5000000*(c.c5-c.h5)=(44215*(r-500)+21643500)*50+62*c.e5-8*c.e9+6*c.e10+9*c.e11+22*c.e12+8*c.e15+12*c.e18+36*c.e19+68*c.e20+50*c.e4+c.f4 ∧
  -50000≤c.e5 ∧ c.e5≤50000 ∧ -25≤c.f5 ∧ c.f5≤25 ∧
  5000000*c.c6=(51104*(r-500)+25294500)*50-30*c.e6-5*c.e8-5*c.e9-8*c.e10+16*c.e11+46*c.e12+14*c.e13+6*c.e18+48*c.e19+68*c.e20+50*c.e5+c.f5 ∧
  -50000≤c.e6 ∧ c.e6≤50000 ∧ -25≤c.f6 ∧ c.f6≤25 ∧
  5000000*c.c7=(56493*(r-500)+28042500)*50-7*c.e8-13*c.e10+18*c.e11+55*c.e12+18*c.e13+4*c.e18+53*c.e19+68*c.e20+50*c.e6+c.f6 ∧
  -50000≤c.e7 ∧ c.e7≤50000 ∧ -25≤c.f7 ∧ c.f7≤25 ∧
  5000000*c.c8=(57917*(r-500)+28751500)*50-7*c.e8+18*c.e11+55*c.e12+19*c.e13+53*c.e19+68*c.e20+50*c.e7+c.f7 ∧
  -50000≤c.e8 ∧ c.e8≤50000 ∧ -25≤c.f8 ∧ c.f8≤25 ∧
  5000000*c.c9=(62820*(r-500)+31286500)*50-6*c.e9+13*c.e11+37*c.e12+9*c.e13+6*c.e15+8*c.e18+43*c.e19+68*c.e20+50*c.e8+c.f8 ∧
  -50000≤c.e9 ∧ c.e9≤50000 ∧ -25≤c.f9 ∧ c.f9≤25 ∧
  5000000*c.c10=(65584*(r-500)+32602500)*50+17*c.e11+49*c.e12+16*c.e13+4*c.e15+50*c.e19+68*c.e20+50*c.e9+c.f9 ∧
  -50000≤c.e10 ∧ c.e10≤50000 ∧ -25≤c.f10 ∧ c.f10≤25 ∧
  5000000*c.c11=(66161*(r-500)+32947000)*50+13*c.e11+35*c.e12+8*c.e13+6*c.e15+9*c.e18+42*c.e19+68*c.e20+50*c.e10+c.f10 ∧
  -50000≤c.e11 ∧ c.e11≤50000 ∧ -25≤c.f11 ∧ c.f11≤25 ∧
  5000000*c.c13=(67379*(r-500)+33681000)*50+158*c.e12+10*c.e13+8*c.e18+44*c.e19+68*c.e20+50*c.e11+c.f11 ∧
  -50000≤c.e12 ∧ c.e12≤50000 ∧ -25≤c.f12 ∧ c.f12≤25 ∧
  5000000*c.c12=(67049*(r-500)+33372000)*50+15*c.e13+4*c.e15+5*c.e18+49*c.e19+68*c.e20+50*c.e12+c.f12 ∧
  -50000≤c.e13 ∧ c.e13≤50000 ∧ -25≤c.f13 ∧ c.f13≤25 ∧
  5000000*c.c15=(72922*(r-500)+36067000)*50+50*c.e14-128*c.e18+50*c.e19+68*c.e20+50*c.e13+c.f13 ∧
  -50000≤c.e14 ∧ c.e14≤50000 ∧ -25≤c.f14 ∧ c.f14≤25 ∧
  5000000*c.c16=(75462*(r-500)+37603000)*50+6*c.e15+31*c.e18+41*c.e19+68*c.e20+50*c.e14+c.f14 ∧
  -50000≤c.e15 ∧ c.e15≤50000 ∧ -25≤c.f15 ∧ c.f15≤25 ∧
  5000000*c.c18=(79441*(r-500)+39670000)*50+50*c.e16+50*c.e17+47*c.e18+41*c.e19+68*c.e20+50*c.e15+c.f15 ∧
  -50000≤c.e16 ∧ c.e16≤50000 ∧ -25≤c.f16 ∧ c.f16≤25 ∧
  5000000*c.c17=(78050*(r-500)+38664500)*50+216*c.e18+47*c.e19+68*c.e20+50*c.e16+c.f16 ∧
  -50000≤c.e17 ∧ c.e17≤50000 ∧ -25≤c.f17 ∧ c.f17≤25 ∧
  5000000*c.c19=(82240*(r-500)+40909000)*50+54*c.e18+47*c.e19+68*c.e20+50*c.e17+c.f17 ∧
  -50000≤c.e18 ∧ c.e18≤50000 ∧ -25≤c.f18 ∧ c.f18≤25 ∧
  5000000*c.c20=(82846*(r-500)+41250500)*50+44*c.e19+68*c.e20+50*c.e18+c.f18 ∧
  -50000≤c.e19 ∧ c.e19≤50000 ∧ -25≤c.f19 ∧ c.f19≤25 ∧
  5000000*c.c14=(70941*(r-500)+35276000)*50+68*c.e20+50*c.e19+c.f19 ∧
  -50000≤c.e20 ∧ c.e20≤50000 ∧ -25≤c.f20 ∧ c.f20≤25 ∧
  5000000*c.c1=(668*(r-500)+647000)*50+50*c.e20+c.f20

def X0 (c : Cuts) (H : Int) := H+2*c.c1-4*c.c2+3*c.c3+4*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B0 (_c : Cuts) (H : Int) := H
def X1 (c : Cuts) (H : Int) := H-15*c.c1-4*c.c2+3*c.c3+4*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B1 (c : Cuts) (H : Int) := H+2*c.c1
def X2 (c : Cuts) (H : Int) := H+c.c1-20*c.c2+3*c.c3+4*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B2 (c : Cuts) (H : Int) := H+c.c1+c.c2
def X3 (c : Cuts) (H : Int) := H+c.c1-3*c.c2-14*c.c3+4*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B3 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+4*c.c3
def X4 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3-12*c.c4+c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B4 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+2*c.c4
def X5 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4-14*c.c5-5*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B5 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4-c.c5
def X6 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-20*c.c6-4*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B6 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-2*c.c6
def X7 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-20*c.c7-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B7 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6+2*c.c7
def X8 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-17*c.c8-c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B8 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7+5*c.c8
def X9 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-17*c.c9-3*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B9 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8+6*c.c9
def X10 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-19*c.c10-c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B10 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9+7*c.c10
def X11 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-18*c.c11-3*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B11 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10+9*c.c11
def X12 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-20*c.c12+7*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B12 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11+10*c.c12
def X13 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12-11*c.c13-4*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B13 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+12*c.c13
def X14 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-19*c.c14+4*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B14 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13+8*c.c14
def X15 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14-12*c.c15-4*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B15 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+11*c.c15
def X16 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-18*c.c16-3*c.c17+3*c.c18-3*c.c19+30*c.c20
def B16 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15+9*c.c16
def X17 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-18*c.c17+3*c.c18-3*c.c19+30*c.c20
def B17 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16+12*c.c17
def X18 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17-13*c.c18-3*c.c19+30*c.c20
def B18 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17+14*c.c18
def X19 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17+c.c18-17*c.c19+30*c.c20
def B19 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17+c.c18+13*c.c19
def X20 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17+c.c18-2*c.c19+15*c.c20
def B20 (c : Cuts) (H : Int) := H+c.c1-3*c.c2+2*c.c3+3*c.c4+c.c5-4*c.c6-3*c.c7-c.c8-c.c9-2*c.c10-c.c11-2*c.c12+4*c.c13-3*c.c14+2*c.c15-3*c.c16-2*c.c17+c.c18-2*c.c19+15*c.c20

variable {c : Cuts}

theorem rounded (a : Int) : ∃ z e f : Int, -50000≤e ∧ e≤50000 ∧ -25≤f ∧ f≤25 ∧ 5000000*z=a+50*e+f := by
  let z:=(a+2500000)/5000000
  let e:=(5000000*z-a+25)/50
  refine ⟨z,e,5000000*z-a-50*e,?_⟩
  unfold e z;omega

theorem residue (v : Int) : ∃ l H a : Int, -1≤l ∧ l≤1 ∧ 1≤H ∧ H≤6 ∧ 16*a=v-3*H-2*l := by
  let z:=1+((11*(v-3))%16)
  let l:=if z≤6 then (0:Int) else if z≤12 then 1 else -1
  let H:=if z≤6 then z else if z≤12 then z-6 else z-10
  refine ⟨l,H,(v-3*H-2*l)/16,?_⟩
  unfold l H z;split <;> try split <;> omega
  all_goals omega

end E612.Lane.Cascade
