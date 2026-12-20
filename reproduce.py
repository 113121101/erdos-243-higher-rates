"""Optional witness generator for Erdos243Higher.lean. Python >= 3.10.
No network, Lean, or third-party packages required. It compares its output to
the checked source. No part of the Lean proof runs this script.
"""
from math import comb
P=[p for p in range(2,700) if all(p%i for i in range(2,p))]
def table(d,p):
 sq={k*k%p for k in range(p)}
 f=[comb(i,d)%p for i in range(max(d+2,p if p>d else min(4*d+25,p**2+2))+2)]
 B={}
 for i in range(d,len(f)-1):
  if f[i] and (f[i-1]==f[i] and f[i+1]!=f[i] or (-(f[i]-f[i-1])*(f[i]-f[i+1]))%p not in sq):
   B[-pow(f[i],-1,p)%p]=i-1
 return B

from pathlib import Path
def more(d,p,B):
 for j in range(max(0,d-2),5*d):
  F=[comb(j+i,d) for i in range(4)]
  if F[2]%p==0 or (p==9 and F[2]%3==0):continue
  r=-pow(F[2],-1,p)%p
  if r in B:continue
  x,y,z,w=[(1+r*f)%p for f in F]
  if not any((w+s*s*y)%p==0 and any((z+a*a*x-(a+s)*y)%p==0 for a in range(p)) for s in range(p)): B[r]=2048+j
def packed(B):
 assert all(0<=v<4095 for v in B.values())
 return str(sum((v+1)<<(12*u) for u,v in B.items()))
def solve(d):
 M=1
 ss=[]
 for p in P:
  if p>d:break
  if 2*d<3*p and p<=d-2: M*=p;ss.append((p,0))
 for p in P:
  if p>d+6 or M>2*d**3:break
  B=table(d,p)
  if p<=7:more(d,p,B)
  if M%p and len(B)==p-1:
   M*=p;ss.append((p,packed(B)))
 S={s*i for i in range(M,2*d**3+1,M) for s in [-1,1]}
 N=len(S)
 lst=[]
 for p in sorted(P+[9]):
  if not S:break
  if M%p==0:continue
  B=table(d,p) if p!=9 else {}
  if p<=19:more(d,p,B)
  D={x%p for x in S}&B.keys()
  if D:
   lst.append((p,packed({a:B[a] for a in D})))
   S={x for x in S if x%p not in B}
 assert not S,(d,S)
 stats.append((d,M,N,len(lst),max([p for p,_ in lst]+[0])))
 o=f"private theorem d{d} {{t : ℤ}} (h : Good {d} t) (ht : 0 < t.natAbs) (hb : t.natAbs ≤ 2*{d}^3) : False := by\n"
 f='(one_dvd _)' if not ss else None
 for p,w in ss:
  e=f"(force h {p} (by decide +kernel) (by decide) (by decide))" if w==0 else f"(hard h {p} {w} (by decide) (by decide +kernel))"
  f=e if f is None else f"(combine {f} {e} (by decide +kernel))"
 o+=f"  have hd : {M} ∣ t.natAbs := {f}\n"
 if not lst: o+=f'  have := Nat.le_of_dvd ht hd\n  norm_num at hb\n  omega\n'
 else:
  o+=f'  exact exclude h ht hb {M} hd\n    ['+',\n     '.join(f'({p}, {w})' for p,w in lst)+'] (by decide +kernel) (by decide +kernel)\n'
 return o

stats=[]
small='\n'.join(solve(d) for d in range(4,49))

def prime(n):
 return all(n%j for j in range(2,int(n**0.5)+1))
o=['''
theorem small {d : ℕ} {t : ℤ} (h : Good d t) (ht : 0 < t.natAbs)
    (hb : t.natAbs ≤ 2*d^3) (hl : 4 ≤ d) (hu : d ≤ 48) : False := by
  have ec : '''+' ∨ '.join('d = '+str(i) for i in range(4,49))+''' := by omega
  rcases ec with '''+' | '.join(['rfl']*45)]
for i in range(4,49):
 o.append(f'  · exact d{i} h ht hb')
l=49
rows=[]
while l<=12001:
 a,b,c,e=sorted([p for p in range(l-2,2,-1) if prime(p)][:4])
 u=(3*a-1)//2
 assert u>=l and 2*u**3<a*b*c*e
 rows.append((l,u,a,b,c,e))
 o.append(f"""
private theorem block{l} {{d : ℕ}} {{t : ℤ}} (h : Good d t)
    (hb : t.natAbs ≤ 2*d^3) (ht : 0 < t.natAbs)
    (hl : {l} ≤ d) (hu : d ≤ {u}) : False := by""")
 prev=None
 for p in (a,b,c,e):
  o.append(f'  have h{p} := force h {p} (by norm_num) (by omega) (by omega)')
  prev=f'h{p}' if not prev else f'(combine {prev} h{p} (by decide +kernel))'
 o.append(f'  have he : {a*b*c*e} ≤ t.natAbs := Nat.le_of_dvd ht {prev}')
 o.append(f'  have hle : 2*d^3 ≤ 2*{u}^3 := by gcongr')
 o.append(f'  exact (by decide : ¬ {a*b*c*e} ≤ 2*{u}^3) (he.trans (hb.trans hle))')
 l=u+1
o.append("""
theorem medium {d : ℕ} {t : ℤ} (h : Good d t) (ht : 0 < t.natAbs)
    (hb : t.natAbs ≤ 2*d^3) (hl : 49 ≤ d) (hu : d < 12002) : False := by""")
for l,u,*_ in rows:
 o.append(f'  by_cases h{l} : d ≤ {u}')
 o.append(f'  · exact block{l} h hb ht (by omega) h{l}')
o.append('  omega\nend Rates\n')

medium='\n'.join(o)
src=Path(__file__).with_name("Erdos243Higher.lean").read_text(encoding="utf-8")
for part in (small,medium):
 if part.strip() not in src:
  raise ValueError("certificate text does not match")
print("d,divisor,signed_residuals,modulus_tables,largest_secondary_modulus")
for row in stats: print(*row,sep=",")
print("Finite degrees:",len(stats))
print("Initial signed candidates:",sum(4*d**3 for d in range(4,49)))
print("Residual signed candidates after divisibility:",sum(r[2] for r in stats))
print("Intervals:", len(rows), "from",rows[0][0],"through",rows[-1][1])
print("Generated Lean certificates match.")
