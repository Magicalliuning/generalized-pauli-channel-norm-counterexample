"""Test WEYL4 against the maximal-output formula, using rational field coefficients only.
No authors' matrix routines, symbolic algebra packages, tolerance, or eigenvalue solver."""
from auditlib import *
from fractions import Fraction as Q
a=Audit(sys.argv[1]);mode=sys.argv[2:]
P1=prior/'Pauli-1810.05160v1.pdf'
P2=prior/'Axes-0611106v1.pdf'
for f in (P1,P2,zc/'WEYL4.md'):
    a.note('source',[str(f.relative_to(inp)),sha(f)])
if 'pdf' in mode:
    run=root.parent/'j5_zeta2/printlib/usr'
    a.env.update(LD_LIBRARY_PATH=str(run/'lib/x86_64-linux-gnu')+':'+str(run/'lib'),HOME=str(a.tmp),XDG_CACHE_HOME=str(a.tmp/'tmp'),XDG_CONFIG_HOME=str(a.tmp/'tmp'),FONTCONFIG_PATH=str(run.parent/'etc/fonts'),FONTCONFIG_FILE=str(run.parent/'etc/fonts/fonts.conf'))
    if not P(a.env['FONTCONFIG_FILE']).exists():
        new(a.tmp/'fonts.conf','<?xml version="1.0"?>\n<fontconfig><dir>'+str(run/'share/fonts')+'</dir><cachedir>'+str(a.tmp/'tmp')+'</cachedir></fontconfig>\n')
        a.env['FONTCONFIG_FILE']=str(a.tmp/'fonts.conf');a.env['FONTCONFIG_PATH']=str(a.tmp)
    for fp,label,pages in [(P1,'pauli',[1,2,3,4]),(P2,'axes',[22,23,38])]:
        need(fp.read_bytes().startswith(b'%PDF-'),'file type')
        meta=a.run(label+'-meta',a.tmp,[run/'bin/pdfinfo',fp])
        for i in pages:
            pref=label+'-'+str(i)
            a.run(pref,a.tmp,[run/'bin/pdftoppm','-f',str(i),'-l',str(i),'-r','105','-png','-singlefile',fp,a.dir/pref])
            f=a.dir/(pref+'.png');need(f.stat().st_size>4000,'render')
            a.note('image',[pref,sha(f)])
# Elements are four rational coefficients of 1, sqrt(-3), sqrt(-11), sqrt(-3)*sqrt(-11).
class E(tuple):
    def __new__(cls,c=0,b=0,d=0,e=0):return tuple.__new__(cls,map(Q,(c,b,d,e)))
    def __add__(x,y):return E(*(r+s for r,s in zip(x,lift(y))))
    __radd__=__add__
    def __neg__(x):return E(*[-v for v in x])
    def __sub__(x,y):return x+(-lift(y))
    def __rsub__(x,y):return lift(y)-x
    def __mul__(x,y):
        z=[Q(0)]*4
        y=lift(y)
        for i,s in enumerate(x):
            if s:
                for j,t in enumerate(y):
                    if t:z[i^j]+=s*t*((1,-3,-11,33)[i&j])
        return E(*z)
    __rmul__=__mul__
    def bar(x):return E(x[0],-x[1],-x[2],x[3])
    def rational(x):
        need(x[1:]==(0,0,0),str(x))
        return x[0]
def lift(x):return x if isinstance(x,E) else E(x)
def matrix(n,f):return tuple(tuple(lift(f(i,j)) for j in range(n)) for i in range(n))
def adj(x):return matrix(len(x),lambda i,j:x[j][i].bar())
def mul(x,y):
    need(len(x)==len(y),'product')
    return matrix(len(x),lambda i,j:sum(x[i][t]*y[t][j] for t in range(len(x))))
def scale(q,x):return matrix(len(x),lambda i,j:lift(q)*x[i][j])
def plus(*xs):return matrix(len(xs[0]),lambda i,j:sum(x[i][j] for x in xs))
def trace(x):return sum(x[i][i] for i in range(len(x)))
def outer(x):return matrix(len(x),lambda i,j:lift(x[i])*lift(x[j]).bar())
def diag(x):return [[str(c.rational()) for c in row] for row in x]
def proj(x,n):
    r=outer(x);need(trace(r)==E(n) and n>0,'length')
    A=scale(Q(1,n),r)
    need(A==adj(A) and trace(A)==E(1) and mul(A,A)==A,'pure')
    return A
def overlap(x,y):return trace(mul(x,y)).rational()
def transform(u,x):return mul(mul(u,x),adj(u))
def identity(n):return matrix(n,lambda i,j:int(i==j))
def dephase(ps,x):return plus(*(transform(p,x) for p in ps))
def tensor(x,y):return matrix(9,lambda i,j:x[i//3][j//3]*y[i%3][j%3])
def chars(c):
    t=trace(c);u=trace(mul(c,c));v=trace(mul(mul(c,c),c))
    ch=[E(1),-t,(t*t-u)*Q(1,2),-(t*t*t-t*u*3+v*2)*Q(1,6)]
    need(all(q==q.bar() for q in ch),'non-real characteristic polynomial')
    if not any(q[3] for q in ch):return [q.rational() for q in ch]
    return [{'rational':q[0],'sqrt33':-q[3]} for q in ch]
if 'exact' in mode:
    I=identity(3);z=E(1,0,1)
    w=E(Q(-1,2),Q(1,2));r=[E(1),w,w*w]
    need(w*w==w.bar() and sum(r)==E() and z*z.bar()==E(12),'field')
    rg=range(3);ag=range(4)
    reps=[[proj([int(i==k) for i in rg],1) for k in rg]]
    reps.extend([[proj([1,r[(b+k)%3],r[(b-k)%3]],3) for k in rg] for b in rg])
    for i in ag:
        need(plus(*reps[i])==I,'completeness')
        for j,k,l in itertools.product(ag,rg,rg):
            need(overlap(reps[i][k],reps[j][l])==(int(k==l) if i==j else Q(1,3)),'MUB')
    X=matrix(3,lambda i,j:int(j==(i+1)%3));Z=matrix(3,lambda i,j:r[i] if i==j else 0)
    U=[X,adj(X),Z,adj(Z)]
    for i,j in itertools.product(range(4),repeat=2):
        need(mul(U[i],adj(U[i]))==I and trace(mul(U[i],adj(U[j])))==E(3*int(i==j)),'unitary')
    W=plus(*(proj([q for row in u for q in row],3) for u in U))
    need(W==adj(W) and mul(W,W)==W and trace(W)==E(4),'rank')
    need(W==matrix(9,lambda i,j:int(i==j and i//3==i%3)+
         (Q(-1 if i//3==i%3 else 1,3) if (i%3-i//3-j%3+j//3)%3==0 else 0)),'WEYL4 formula')
    def randomU(x):return scale(Q(1,4),plus(*(transform(u,x) for u in U)))
    a.note('setup',dict(rays=12,inner_products=144,rank=4,W=diag(W)))
    trials=[('boundary',[Q(0),Q(1,2),Q(1,2),Q(0),Q(0)],Q(0),Q(1,2),Q(7,12),Q(3,5)),
            ('interior',[Q(1,18),Q(13,36),Q(13,36),Q(1,9),Q(1,9)],Q(1,2),Q(5,12),Q(11,24),Q(7,15)),
            ('plus',[Q(n,72) for n in [4,27,25,9,7]],None,Q(31,72),Q(197,432),Q(7,15)),
            ('minus',[Q(n,72) for n in [4,27,25,11,5]],None,Q(7,16),Q(197,432),Q(7,15))]
    rotations=[plus(*(scale(r[k],reps[a0][k]) for k in rg)) for a0 in ag]
    for u in rotations:need(mul(u,adj(u))==I and mul(u,u)==adj(u),'axis unitary')
    witnesses=[('rational',[1,-1,0],[1,1,-1],2,3,Q(0),[Q(1,3),Q(4,9)]),
               ('Weyl4',[6,z.bar(),z.bar()],[6,z,z],60,60,Q(3,25),[Q(11,25)]*2)]
    for label,p,delta,rhs,test0,test1 in trials:
        need(sum(p)==1 and min(p)>=0 and (label=='boundary' or min(p)>0),'simplex')
        vals=[(3*(p[0]+x)-1)/2 for x in p[1:]]
        need(Q(-1,2)<=sum(vals)<=1+3*min(vals),'Fujiwara-Algoet')
        need(max(1+2*max(vals),1-min(vals))/3==rhs,'eq 36')
        def channel(x):
            return plus(scale((3*p[0]-1)/2,x),*(scale(3*p[j+1]/2,dephase(reps[j],x)) for j in ag))
        def kraus(x):
            return plus(scale(p[0],x),*(scale(p[i+1]/2,transform(u,x)) for i in ag for u in (rotations[i],adj(rotations[i]))))
        if delta is None:
            need(len(set(vals))==4 and (1+2*max(vals)>1-min(vals))==(label=='plus') and 2*max(vals)!=-min(vals),'tie')
        for i,j in itertools.product(rg,rg):
            F=matrix(3,lambda r,c:int((r,c)==(i,j)))
            actual=channel(F)
            expect=kraus(F)
            if delta is not None:
                need(expect==plus(scale(1-delta,randomU(F)),scale(trace(F)*(delta/3),I)),'Weyl mixture')
            need(actual==expect and trace(actual)==trace(F),'channel on matrix units')
        need(channel(I)==I,'unital')
        axisbest=[]
        for i in ag:
            for k in rg:
                A=reps[i][k]
                need(channel(A)==plus(scale(vals[i],A),scale((1-vals[i])/3,I)),'axis spectrum')
                axisbest.append(max((1+2*vals[i])/3,(1-vals[i])/3))
        need(max(axisbest)==rhs and (delta is None or min(axisbest)==rhs),'maximal axis')
        a.note('formula',dict(mode=label,prob=p,eigen=vals,rhs=rhs,matrix_units=9,axes=12,axis_candidates=axisbest[::3]))
        for (name,x,y,dx,dy,st,meas),target in zip(witnesses,(test0,test1)):
            A=proj(x,dx);C=proj(y,dy);Y=channel(A);test=overlap(C,Y)
            d=[overlap(C,dephase(reps[j],A)) for j in range(2)]
            full=[overlap(C,dephase(reps[j],A)) for j in ag]
            need(full[2:]==([Q(1,9)]*2 if name=='rational' else [Q(3,25)]*2) and sum(full)==1+st,'MUB expansion')
            base=overlap(tensor(C,matrix(3,lambda i,j:A[j][i])),W)
            need(overlap(C,A)==st and d==meas and base==Q(4,3)*overlap(C,randomU(A)),'vectorization')
            need(test==target and test>rhs and Y==adj(Y) and trace(Y)==E(1),'inequality')
            coeffs=[3*d0-1 for d0 in full]
            need(sum(coeffs)==3*st-1 and (1+sum(x0*y0 for x0,y0 in zip(coeffs,vals)))/3==test,'eq 39 decomposition')
            if label=='boundary':
                norm4=trace(mul(mul(Y,Y),mul(Y,Y))).rational()
                axes4=[trace(mul(mul(t,t),mul(t,t))).rational() for j in ag for t in [channel(xi) for xi in reps[j]]]
                need(max(axes4)==Q(1,8) and min(axes4)==Q(9,128) and norm4>max(axes4),'p4 non-axis')
                need(norm4==(Q(65,512) if name=='rational' else Q(689,5000)) and Q(6,5)**4>2,'finite norm')
                a.note('finite_p',dict(witness=name,power=4,trace_power=norm4,axes=axes4[::3],margin=norm4-max(axes4)))
                if name=='rational':
                    need(Y==scale(Q(1,8),matrix(3,lambda i,j:[[3,1,-1],[1,3,-1],[-1,-1,2]][i][j])),'small output')
                    a.note('rational',dict(input=diag(A),measurement=diag(C),output=diag(Y)))
                else:
                    need(base==Q(4,5) and mul(Y,C)==scale(Q(3,5),C),'endpoint eigenvector')
                    need(chars(Y)==[1,Q(-1),Q(27,100),Q(-9,500)],'characteristic polynomial')
            a.note('test',dict(channel=label,witness=name,mutual=st,dephased=full,coefficients=coeffs,output=test,rhs=rhs,strict_margin=test-rhs,original_PW_overlap=base,characteristic=chars(Y)))
            print(label,name,str(test),'>',str(rhs),flush=True)
    need(overlap(proj([6,z,z],60),randomU(proj([6,z,z],60)))!=Q(3,5),'missing conjugation not detected')
    a.note('control','opposite conjugation changes the result')
a.end()
