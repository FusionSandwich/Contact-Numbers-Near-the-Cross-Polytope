# SPDX-License-Identifier: LicenseRef-MITNC-1.0
# asm.py gendir outdir : write the files that combine the checked certificates
import sys
g,o=sys.argv[1],sys.argv[2]
meta={}
for l in open(g+'/meta'):
    r,n,h,k=map(int,l.split()); meta[(r,n)]=(h,k)
mods={}
for l in open(g+'/mods'):
    a,s,c=l.split(); r,n,i=map(int,a[1:].split('_')); mods.setdefault((r,n),[]).append((i,int(s),int(c)))
H="/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/\n"
low={2:(0,14),3:(1,20),4:(2,28),5:(3,36),6:(4,46)}
def chunks(r,n,fn,concl):
    L=sorted(mods[(r,n)]); s=''
    for i,st,c in L:
        s+='  have l%d : D%d_%d_%d.length = %d := by decide +kernel\n'%(i,r,n,i,c)
        s+='  have c%d := %s D%d_%d_%d %d C%d_%d_%d\n'%(i,fn,r,n,i,st,r,n,i)
    s+='  intro k hk\n'
    for i,st,c in L[:-1]:
        s+='  rcases Nat.lt_or_ge k %d with h | h\n  · exact c%d k (by omega) (by omega)\n'%(st+c,i)
    i,st,c=L[-1]
    s+='  exact c%d k (by omega) (by omega)\n'%i
    return s
def tab(r,n): return 'T%d_%d'%(r,n) if meta.get((r,n),(0,0))[1] else '(.leaf 0)'
s=H+''.join('import ContactProofs.Search.Data.C%d_%d_%d\n'%(r,n,i) for (r,n) in sorted(mods) if r<=6 for i,_,_ in sorted(mods[(r,n)]))
s+='\n/-! # All graphs at the levels two to six -/\n\nnamespace ContactProofs.Search\n\n'
s+='theorem cover2_0 : Covers 2 0 0 14 1 T2_0 := covers_zero (by decide +kernel)\n\n'
for r in range(2,7):
    d,b=low[r]
    for n in range(0,12):
        if (r,n) not in mods: continue
        src=2 if r==2 else r-1
        N,K=meta[(src,n)]; assert (N==K or src>=6),(src,n)
        T=meta.get((r,n+1),(0,0))[0]
        s+='theorem good%d_%d : ∀ k < %d, Good %d %d %d %d %d %s (T%d_%d.get k) := by\n'%(r,n,N,r,n,d,b,T,tab(r,n+1),src,n)
        s+=chunks(r,n,'runLow_sound (by norm_num)',None)+'\n'
        dd,bb=low[src]
        s+='theorem cover%d_%d : Covers %d %d %d %d %d %s :=\n  covers_next %s good%d_%d (by omega) (by intros; omega)\n\n'%(r,n+1,r,n+1,d,b,T,tab(r,n+1),
          '(cover2_%d.free (by norm_num) 1)'%n if r==2 else 'cover%d_%d'%(src,n),r,n)
def lists(r):
    ns=sorted(n for (a,n) in meta if a==r and meta[(a,n)][1])
    t='noncomputable def L%d : Lists where\n  N := fun n => match n with\n'%r
    t+=''.join('    | %d => %d\n'%(n,meta[(r,n)][0]) for n in ns)+'    | _ => 0\n'
    t+='  T := fun n => match n with\n'+''.join('    | %d => T%d_%d\n'%(n,r,n) for n in ns)+'    | _ => .leaf 0\n\n'
    return t
s+=lists(6)
s+='''theorem full6 : Full 6 23 L6.has := by
  intro n G hG h4 ht
  refine Or.inl ?_
  have h1 := hG.size (by norm_num)
  have h2 : ∑ _i : Fin n, 4 ≤ tot G := Finset.sum_le_sum fun i _ => h4 i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h2
  have h3 : n ≤ 11 := by omega
  interval_cases n
'''
for n in range(7,12): s+='  · exact cover6_%d G hG h4 ht\n'%n
s+='\n#print axioms full6\nend ContactProofs.Search\n'
open(o+'/Level6.lean','w').write(s)
for r in range(7,13):
    B=5*r-7
    s=H+'import ContactProofs.Search.Level%d\n'%(r-1)+''.join('import ContactProofs.Search.Data.C%d_%d_%d\n'%(a,n,i) for (a,n) in sorted(mods) if a==r for i,_,_ in sorted(mods[(a,n)]))
    s+='import ContactProofs.Search.Data.T%d\n'%r
    s+='\n/-! # All graphs at level %d -/\n\nnamespace ContactProofs.Search\n\n'%r+lists(r)
    ns=sorted((n for (a,n) in mods if a==r),reverse=True)
    for n in ns:
        K=meta[(r-1,n)][1]; K2=meta.get((r-1,n+1),(0,0))[1]
        s+='theorem safe%d_%d : ∀ k < %d, Safe %d %d L%d.has %d (T%d_%d.get k) := by\n'%(r,n,K,r,B,r,n,r-1,n)
        s+=chunks(r,n,'runNodes_sound (L := L%d.has) (by norm_num) (by norm_num) (fun _ h => %s)\n    (%s)'%(r,
           'h' if meta.get((r,n+1),(0,0))[0] else 'by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k)',
           'safe%d_%d'%(r,n+1) if K2 else 'fun k h => absurd h (Nat.not_lt_zero k)'),None)+'\n'
    ts=sorted(n for (a,n) in meta if a==r and meta[(a,n)][0])
    for n in ts:
        s+='theorem many%d_%d : many %d %d %d T%d_%d = true := by decide +kernel\n'%(r,n,n,2*B,meta[(r,n)][0],r,n)
    s+='\ntheorem full%d : Full %d %d L%d.has := by\n  refine full_next (by norm_num) (by norm_num) full%d ?_ ?_\n'%(r,r,B,r,r-1)
    s+='  · intro n g hg\n    have hg0 := hg\n    obtain ⟨k,hk,_⟩ := hg0\n    change k < L%d.N n at hk\n    unfold L%d at hk\n    dsimp only at hk\n    split at hk\n'%(r,r)
    for n in sorted(n for (a,n) in meta if a==r and meta[(a,n)][1]):
        s+=('    · exact many_sound (by norm_num) many%d_%d hg\n'%(r,n)) if meta[(r,n)][0] else '    · exact absurd hk (Nat.not_lt_zero k)\n'
    s+='    · exact absurd hk (Nat.not_lt_zero k)\n'
    s+='  · intro n k hk\n    unfold L%d at hk\n    dsimp only at hk\n    split at hk\n'%(r-1)
    for n in sorted(n for (a,n) in meta if a==r-1 and meta[(a,n)][1]):
        h,K=meta[(r-1,n)]
        s+='    · exact safe%d_%d k (by omega)\n'%(r,n) if (r,n) in mods else '    · NO DATA %d %d\n'%(r,n)
    s+='    · exact absurd hk (Nat.not_lt_zero k)\n'
    s+='\n#print axioms full%d\nend ContactProofs.Search\n'%r
    open(o+'/Level%d.lean'%r,'w').write(s)
