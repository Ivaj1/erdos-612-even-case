"""An exact obstruction to using these same nine-column prices lower down."""
import json
from fractions import Fraction as Q
from pathlib import Path
from verify import orient

def inspect():
    data=json.loads(Path(__file__).with_name("surface9.json").read_text())
    unit=data["unit"]
    vertices=data["vertices"]
    faces=data["faces"]
    # The affine bound in Nine.size is necessary in the limit at a
    # zero vertex too, provided the face has nonzero interior values.
    def threshold(i):
        x,z,h=vertices[i]
        return Q(1,3)+Q(397*unit,3*(14*unit-x-z-8*abs(h)))
    worst,i,j=max((threshold(i),i,j) for j,t in enumerate(faces)
        if any(vertices[b][2] for b in t) for i in t)
    print("Height test on the first strip requires rank at least",worst,
          "at vertex",i,"of face",j)
    assert 2963<worst<2964
    a,b,c=(vertices[k] for k in faces[j])
    r=2500
    scale=Q(3*r-1,3)
    d=9*(3*r-1)
    for x in range(int(scale*b[0]/unit)-20,int(scale*b[0]/unit)+20):
        for z in range(int(scale*b[1]/unit)-20,int(scale*b[1]/unit)+20):
            p=x*unit/scale,z*unit/scale
            bary=orient(p,b,c),orient(a,p,c),orient(a,b,p)
            if min(bary)<=0:
                continue
            value=sum(l*v[2] for l,v in zip(bary,(a,b,c)))/(unit*sum(bary))
            reach=min(14*r-77-x-z,Q(d-2*x-z,2),Q(d-x-2*z,2))
            if 8*scale*abs(value)>max(0,reach-60):
                print("At rank",r,"widths",x,z,"lie strictly inside the face.")
                print("Price height",value,"and reach",reach,"violate the size test.")
                return
    raise AssertionError("Expected obstructing point missing")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    inspect()
