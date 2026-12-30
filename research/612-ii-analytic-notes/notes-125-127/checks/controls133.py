"""Independent checks for CXXVI. No graph database or rank enumeration."""
from fractions import Fraction as F
from itertools import product
from math import factorial

def price(a,b):
 return max(min(b[i],min(a[:i+1])) for i in range(len(a)))
def dual(a,b):
 return min(max([a[j]]+list(b[:j])) for j in range(len(a)))
def cost(a,b,c,d):
 k=min(len(a),len(c))
 return max(max(c[i]-a[i],d[i]-b[i]) for i in range(k))
nodes=[]
for n in [1,2,3]:
 for a in product([-1,0,1],repeat=n):
  for b in product([-1,0,1],repeat=n):
    if a[-1]<=b[-1]:
        assert price(a,b)==dual(a,b)
        nodes.append((a,b,price(a,b)))
for a,b,p in nodes:
 for c,d,q in nodes:
    assert q-p<=cost(a,b,c,d)
print("Abstract levels, ordered pairs, all bounds verified:", len(nodes),len(nodes)**2)

def offset(m,f,k):return max(a+b+c for a,b,c in zip(m,f,k))
def comparison(m,f,k):
 return m[0]+k[0]+f[-1]+sum(max(b-a+y-x,c-d) for a,b,c,d,x,y in zip(m,m[1:],f,f[1:],k,k[1:]))
for a in range(1,8):
 m=[0,0,a];f=[a,0,0];k=[0,0,0]
 assert offset(m,f,k)==a and comparison(m,f,k)==2*a
print("Sharp and old bound at scale 7:",offset(m,f,k),comparison(m,f,k))

# Coordinates of the shared Rill scale. Only checks the changes of unit.
u=675*factorial(54)
for r in (2000,2001):
 rho=2945*r*u
 assert rho>=10**9
 for s in range(1,55):
  i=u//s
  assert i*s==u and i%675==0
  for j in range(0,s+1):
   L=7;z=13;m=-1
   T=15*1000*2945*i*((s-j)*L+j*z)
   assert T%1000==0
   a=49000*rho-T
   assert (a//1000)*1000==a
   for theta in (37,51):
    cost_num=1000000*theta*2945*i*j*(-m)
    assert F(-cost_num,1000000*theta*2945*u)==F(j*m,s)
 print("Exact partial-step normalization at rank",r)
print("These examples do not establish a new rank bound.")
