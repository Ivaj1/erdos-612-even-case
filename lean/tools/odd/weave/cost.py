from pathlib import Path
def counts(t):
 a=Path(f'.lake/weave/{t}.raw').read_bytes()
 def u(p,b):return int.from_bytes(a[p:p+b],'little')
 n=u(0,4);m=u(4,4);loc=8+n*214+m*105
 runs=[]
 for j in range(2848):
  loc+=3*(5695-2*j)
  b=u(loc,2);loc+=2*(b+2);runs.append(b)
 def cost(x,y,z,b,h,bits,r=0):
  if x>y or y>z:return 0
  if h==1 or (x<y and y<z and not (bits >>r &1)):return 1
  d=h//2;r=4*r;l=(1-b)*d;v=b*d
  return cost(x+l,y+v,z+v,b,d,bits,r+1)+cost(x+v,y+l,z+v,b,d,bits,r+2)+cost(x+v,y+v,z+l,b,d,bits,r+3)+cost(x+v,y+v,z+v,1-b,d,bits,r+4)
 sizes=[]
 for i in range(60):
  row=[]
  for l in range(178-3*i):
   j=i+l//2;b=l%2
   row.append(cost(16*i,16*j,16*(177-i-j-b),b,16,u(loc,11)));loc+=11
  sizes.append(row)
 assert loc==len(a)
 return sizes,runs
if __name__=='__main__':
 for t in [9,8]:
  s,r=counts(t)
  print(t,sum(map(sum,s)),sum(r),max(r),sum(s[0][:129]),sum(r[:2])+sum(r[1500:1503]),sum(r[:15]),list(map(sum,s[:9])))
