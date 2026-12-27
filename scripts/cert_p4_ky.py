"""Two Fourier coefficients and the partial-trace spectrum, rank four.
All constants below are *proposals*. Every entry is proved before use.
"""
from exact import F, need, decimal, reject_change
from math import isqrt

P=F(93,125)
L=3*10**15
p=93*L//125
r=p*(L-p)//L
b0=L//2-2*r
EPS=L//50
U0=68*L//100
R0=61*L//100
BCAP=114*L//100
SCAP=104*L//100
B_COEFF = (15, 20, 25, 30, 35, 40, 45, 50, 60, 80)
B_TANGENTS = (0, 30, 50, 75, 100, 150, 200, 250)
S_COEFF = (15, 20, 25, 30)
S_LIMITS = (0, 50, 80, 110, 130, 150, 160, 170, 180, 190, 200, 210, 220, 230, 240, 260, 280, 320, 360, 400, 480, 600)
B_INTERCEPT = (
    (4079, 5345, 6555, 7707, 8798, 8322, 7622, 6922, 5522, 2722) ,
    (9467, 10715, 11902, 13026, 14082, 15055, 14367, 13667, 12267, 9467) ,
    (13056, 14290, 15459, 16562, 17591, 18529, 18438, 17738, 16338, 13538) ,
    (17540, 18753, 19896, 20967, 21956, 22842, 23106, 22406, 21006, 18206) ,
    (22018, 23207, 24320, 25351, 26290, 26957, 26257, 25557, 24157, 21357) ,
    (30951, 32076, 33103, 34024, 33958, 33258, 32558, 31858, 30458, 27658) ,
    (39831, 40849, 41659, 40959, 40259, 39559, 38859, 38159, 36759, 33959) ,
    (48584, 48660, 47960, 47260, 46560, 45860, 45160, 44460, 43060, 40260) ,
)
S_INTERCEPT = (
    (10921, 10971, 11010, 11056, 11090, 11128, 11148, 11169, 11190, 11213, 11236, 11260, 11285, 11311, 11337, 11393, 11453, 11582, 11726, 11885, 12255, 12934) ,
    (14655, 14747, 14820, 14908, 14975, 15048, 15087, 15128, 15171, 15215, 15261, 15309, 15360, 15412, 15466, 15580, 15703, 15978, 16299, 16679, 17356, 18127) ,
    (18445, 18598, 18724, 18877, 18995, 19127, 19198, 19274, 19353, 19437, 19526, 19620, 19720, 19827, 19943, 20227, 20507, 21019, 21466, 21879, 22547, 23321) ,
    (22293, 22537, 22746, 23011, 23227, 23557, 23754, 23942, 24125, 24305, 24481, 24646, 24814, 24974, 25122, 25423, 25706, 26217, 26665, 27079, 27747, 28514) ,
)

def up(x,y):
    return -((-x)//y)


def rootdown(x):
    z=isqrt(x)
    need(z*z<=x<(z+1)**2,'root enclosure')
    return z


def rootup(x):
    z=rootdown(x)
    return z+(z*z<x)


def tables(mod_basis=0,mod_sign=0):
    # k,g,q are in thousandths, intercepts are in millionths.
    need(F(p,L)==P and p*(L-p)==r*L and L%3000000==0,"fixed point grid")
    need(L//2<U0<p and min(L//4-r,U0*(L-U0)//L-r)>EPS,"small u")
    need(p*p*L>(L+R0)**2*(r+EPS),"phase slope")
    need(len(B_INTERCEPT)==len(B_TANGENTS) and B_TANGENTS[0]==0 and
         len(S_INTERCEPT)==len(S_COEFF),"table rows")
    basis=[]
    for k,row in zip(B_TANGENTS,B_INTERCEPT):
        need(0<=2*k*L<=1000*U0 and len(row)==len(B_COEFF),"basis dimensions")
        for g,w in zip(B_COEFF,row):
            need(g>=0,"basis slope")
            basis.append((k,g,(w+mod_basis)*(L//1000)))
    sign=[]
    for g,row in zip(S_COEFF,S_INTERCEPT):
        need(g>=0 and len(row)==len(S_LIMITS),"sign dimensions")
        for q,w in zip(S_LIMITS,row):
            need(q>=0,"sign limit")
            sign.append((q,g,(w-mod_sign)*(L//1000)))
    # Tail u<=1/2. Use D1>=1, both capped arguments at their maxima.
    need(all(1000*(L//4-r)>g*(BCAP-L)+w for k,g,w in basis),"basis tail")
    need(all(1000*EPS>g*SCAP-w for q,g,w in sign),"sign tail")
    stack=[((L//2,p,0,L//4),basis,sign,0)]
    leaves=depth=trials=0
    while stack:
        (ul,uh,zl,zh),bs,ss,j=stack.pop()
        vl=max(zl,(L-uh)//2,L-uh-zh)
        vh=min(uh,L-ul-zl)
        if vl>vh:
            leaves+=1
            continue
        need(vl>0 and L//2<=ul<=uh<=p,"spectrum")
        delta=(uh*(L-uh)+vl*zl)//L-r
        dh=up(ul*(L-ul)+vh*zh,L)-r
        D1=max(0,(L-p-up(p-ul,3))*(rootdown(ul*L*L//vh)-L)//L)
        # When delta >= EPS use the cap directly; for a mixed box test
        # this case separately with lower bound EPS on the deficit.
        E=M=0
        if delta<EPS:
            cz=rootup(zh*(p-zh))
            Y=min(p-vl,up((rootup(ul*(p-ul))+cz)**2,vl))
            E=up((p+rootup((p-ul)*(p-vl+3*Y)))*L,rootdown(ul*vl))-L
            M=up(((uh-vl)*rootup((p-ul)*L)+rootup(uh*L)*cz)*L,rootdown(ul*L)*vl)
        trials+=len(bs)+len(ss)
        B=[]
        for k,g,w in bs:
            if ((delta<EPS and 1000*delta+k*D1<g*(min(BCAP,E)-L)+w)
                or (dh>=EPS and 1000*max(delta,EPS)+k*D1<g*(BCAP-L)+w)):
                B.append((k,g,w))
        S=[]
        if delta<EPS:
            for q,g,w in ss:
                if 1000*delta<g*min(SCAP,E+up(q*M,1000))-w:
                    S.append((q,g,w))
        if not B and not S:
            leaves+=1
            depth=max(depth,j)
            continue
        if j>=48:
            need(False,"unproved profile at "+str((ul,uh,zl,zh,B[:1],S[:1])))
        if uh-ul>=zh-zl:
            m=(ul+uh)//2
            boxes=[(ul,m,zl,zh),(m,uh,zl,zh)]
        else:
            m=(zl+zh)//2
            boxes=[(ul,uh,zl,m),(ul,uh,m,zh)]
        stack.extend((box,B,S,j+1) for box in boxes)
    return len(basis),len(sign),leaves,depth,trials


THRESHOLDS=tuple(i*(L//1000) for i in (315,305,325,295,285,275,265,255))
KS=tuple(k*(L//1000) for k in B_TANGENTS)
YS=tuple(U0-rootdown(U0*(U0-2*k)) for k in KS)
LINES=tuple(tuple((g,c*(L//1000)) for c,g in zip(row,B_COEFF)) for row in B_INTERCEPT)


def basis_profile(alpha):
    a=alpha-L
    return [max(g*a+c for g,c in row)//1000 for row in LINES]


def sign_floor(lo,hi,s0,phase=True):
    a,b,c,e=lo
    A,B,C,E=hi
    top0=a*(L-a+b)//L
    top1=up(A*(L-A+B),L)
    # Ky Fan on the real orthocomplement of the sign vector.
    diff=max(0,top0-up((L-e-s0)*L-e*max(0,c-E),2*L)) if phase else 0
    alpha=min(SCAP,(s0*L+R0*diff)//top1)
    var=sum(hi[i]*hi[j]*(hi[i]-lo[j])**2 for i in range(4) for j in range(i+1,4))
    bound=rootup(up(var,L*L))
    for i,q in enumerate(S_LIMITS):
        if q*top0>=1000*bound:
            return max(0,max(g*alpha//1000-row[i]*(L//1000000)
                          for g,row in zip(S_COEFF,S_INTERCEPT)))
    return 0


def estimate(lo,hi,phase,multi,signs):
    a,b,c,e=lo
    A,B,C,E=hi
    s0=L//4+sum(max(0,x-L//4,L//4-y)**2 for x,y in zip(lo,hi))//L
    s1=min(A,L//4+up(sum(max((x-L//4)**2,(y-L//4)**2)
                                for x,y in zip(lo,hi)),L))
    budget=L//6-r+up(b0*s1,L)
    if budget<0:return 1,-budget
    charge=sign_floor(lo,hi,s0,phase) if signs else 0
    # (4*lambda+R0*(T-t'))/(3*T+t') for the two remaining largest weights.
    profiles=[]
    for i,j,k in ((0,1,2),(1,0,2),(2,0,1),(3,0,1)):
        if phase:
            effective=(4*lo[i]*L+R0*max(0,lo[j]-hi[k]))//(3*hi[j]+hi[k])
        else:effective=lo[i]*L//hi[j]
        profiles.append(basis_profile(min(BCAP,effective)))
    base=[max(0,row[0]) for row in profiles]
    # Use the best tangent to the top-only variance estimate.
    lead=max(k*(3*a-L)//(3*a)-up(k*k,3*L)+v
             for k,v in zip(KS,profiles[0]))
    first=[max(lead,base[0])]+base[1:]
    value=charge+sum(2*t*t*x for t,x in zip(lo,first))//(L*L)-budget
    if value>0 or not multi:return 2,value
    # All marginal directions, with a common scalar threshold.
    for m in THRESHOLDS:
        total=0
        for t,row,plain in zip(lo,profiles,base):
            pay=plain
            if 4*t>=3*A:
                extra=max(v+k-up(y*m,t) for k,y,v in zip(KS,YS,row))
                pay=max(plain,min(EPS,extra))
            total+=2*t*t*pay
        value=charge+total//(L*L)-up(3*(L//3-m)**2,L)-budget
        if value>0:return 3,value
    return 4,value


def weights(phase=True,multi=True,signs=True):
    # For a>=1/2, V>=3/2*(a-1/3)^2 and sum(t_i^2)<=a.
    need(3*(L//2-L//3)**2>2*(L//6-r)*L+b0*L and
         3*(L//2-L//3)>b0,"large weight tail")
    need(all(0<m<L//3 for m in THRESHOLDS),"variance thresholds")
    stack=[([L//4,L//6,0,0],[L//2,L//2,L//2,L//4],0)]
    depth=0;counts=[0]*4;worst=L
    while stack:
        lo,hi,j=stack.pop()
        for _ in range(2):
            for i in (2,1,0):lo[i]=max(lo[i],lo[i+1])
            for i in (1,2,3):hi[i]=min(hi[i],hi[i-1])
            l=sum(lo);h=sum(hi)
            for i in range(4):
                lo[i],hi[i]=max(lo[i],L-h+hi[i]),min(hi[i],L-l+lo[i])
        if any(x>y for x,y in zip(lo,hi)):
            counts[0]+=1
            continue
        why,v=estimate(lo,hi,phase,multi,signs)
        if v>0:
            counts[why]+=1
            depth=max(depth,j)
            worst=min(worst,v)
            continue
        if j>=51:
            need(False,"unproved weights "+str((lo,hi,v)))
        # Split the three largest weights. The fourth is determined by the sum.
        i=max(range(3),key=lambda i:hi[i]-lo[i])
        m=(lo[i]+hi[i])//2
        need(lo[i]<m<hi[i],"width")
        stack.extend([(lo[:i]+[m]+lo[i+1:],hi[:],j+1),
                      (lo[:],hi[:i]+[m]+hi[i+1:],j+1)])
    return sum(counts),depth,worst,counts


def example(sgn=-1):
    # a=(1,i,0)/sqrt(2), b=(1,sgn*i,0)/sqrt(2).
    # The two orthogonal spaces are skew matrices and the span of I/sqrt(3).
    overlap=F((1+sgn)**2,4)
    bilinear=F((1-sgn)**2,4)
    need(sgn*sgn==1 and overlap==0 and bilinear==1,"isotropic example")
    z=(1-overlap)/2+bilinear/3
    need(z==F(1,2)+F(1,3)==F(5,6) and P<z<F(877485,1000000),"example cap")
    print("PASS skew plus Omega rank 4 universal upper example p_max=5/6")


def certify():
    example()
    out=tables()
    print("PASS Ky Fan profiles basis=%d signs=%d leaves=%d depth=%d trials=%d"%out,flush=True)
    n,k,s,c=weights()
    print("PASS p4>%s weights leaves=%d depth=%d lower=%s orders/budget/top/multi="%
          (P,n,k,decimal(F(s,L),15)),c,flush=True)


def check_point(weights100,phase=True,multi=True,signs=True):
    x=[a*(L//100) for a in weights100]
    need(sum(x)==L and x==sorted(x,reverse=True) and 0<=x[-1]<=x[0]<=L//2,
         "weight witness")
    _,v=estimate(x,x,phase,multi,signs)
    need(v>0,"nonpositive weight margin at "+str(weights100)+"/100: "+str(F(v,L)))


def tampers():
    one=(33,32,24,11)
    two=(31,31,31,7)
    three=(35,35,26,4)
    for w in (one,two,three):check_point(w)
    reject_change("ky remove conjugation",example,1)
    reject_change("ky raise basis intercepts",tables,mod_basis=3000)
    reject_change("ky lower sign intercepts",tables,mod_sign=2000)
    reject_change("ky omit second Fourier coefficient",check_point,one,phase=False)
    reject_change("ky omit simultaneous marginals",check_point,two,multi=False)
    reject_change("ky omit signs",check_point,three,signs=False)


if __name__=="__main__":
    certify()
    tampers()
