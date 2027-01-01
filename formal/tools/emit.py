# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# emit.py gendir outdir lastlevel chunkcost : write the Lean files with tables and certificates
import sys,os
g,o,last,cc=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
H="/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/\n"
meta={}
for l in open(g+'/meta'):
    r,n,h,k=map(int,l.split()); meta[(r,n)]=(h,k)
def wrap(s,w=98):
    out=[];cur=''
    for t in s.split():
        if len(cur)+1+len(t)>w and cur: out.append(cur);cur=t
        else: cur=cur+' '+t if cur else t
    out.append(cur); return '\n'.join(out)
os.makedirs(o,exist_ok=True)
for r in range(2,last+1):
    s=H+"import ContactProofs.Search.Load\n\n/-! # Graphs at level %d -/\n\nnamespace ContactProofs.Search\n\n"%r
    for (a,n),(h,k) in sorted(meta.items()):
        if a==r: s+='table T%d_%d "%s"\n\n'%(r,n,wrap(open(g+'/T_%d_%d'%(r,n)).read()))
    open(o+'/T%d.lean'%r,'w').write(s+"end ContactProofs.Search\n")
mods=[]
def lit(n): return 'nat_lit %d'%n
for r in range(2,last+1):
    for n in range(0,30):
        p=g+'/D_%d_%d'%(r,n)
        if not os.path.exists(p): continue
        src=2 if r==2 else r-1
        if (src,n) not in meta: continue
        lines=open(p).read().split('\n')[:-1]
        chunks=[];cur=[];c=0;start=0
        for i,l in enumerate(lines):
            a,b=l.split(' ',1)
            if cur and c+int(a)>cc: chunks.append((start,cur));cur=[];c=0;start=i
            cur.append(b);c+=int(a)
        if cur: chunks.append((start,cur))
        tgt=meta.get((r,n+1),(0,0)); nxt=meta.get((r-1,n+1),(0,0))
        T='T%d_%d'%(r,n+1) if tgt[1] else '(.leaf (nat_lit 0))'
        T2='T%d_%d'%(r-1,n+1) if nxt[1] and r>=7 else '(.leaf (nat_lit 0))'
        U='T%d_%d'%(src,n)
        low={2:(0,14),3:(1,20),4:(2,28),5:(3,36),6:(4,46)}
        for i,(st,c) in enumerate(chunks):
            nm='C%d_%d_%d'%(r,n,i)
            s=H+"import ContactProofs.Search.Data.T%d\n"%src+("import ContactProofs.Search.Data.T%d\n"%r if src!=r else '')+"\nnamespace ContactProofs.Search\n\n"
            s+='nodes D%s "%s"\n\n'%(nm[1:],wrap(' '.join(c)))
            if r<=6: s+='def B%s : Bool :=\n  runLow %s %s %s %s %s %s %s D%s %s\n'%(nm[1:],*['(%s)'%lit(x) for x in (r,n,low[r][0],low[r][1],tgt[0])],T,U,nm[1:],'(%s)'%lit(st))
            else: s+='def B%s : Bool :=\n  runNodes %s %s %s %s %s %s %s %s D%s %s\n'%(nm[1:],*['(%s)'%lit(x) for x in (r,5*r-7,n,tgt[0],nxt[1] if r>=7 else 0)],T,T2,U,nm[1:],'(%s)'%lit(st))
            s=s.replace('def B','noncomputable def B')
            s+='set_option maxRecDepth 20000 in\nchecked C%s : B%s\n\nend ContactProofs.Search\n'%(nm[1:],nm[1:])
            open(o+'/%s.lean'%nm,'w').write(s); mods.append((nm,st,len(c)))
open(g+'/mods','w').write('\n'.join('%s %d %d'%m for m in mods))
print(len(mods))
