"""Real fourth-moment recombination in dimension four. See FOURTH4.md.
All constants below are *proposals*. Every entry is proved before use.
"""
from exact import F, need, decimal, reject_change
from math import isqrt

P=F(149,200)
L=3*10**15
p=149*L//200
r=p*(L-p)//L
b0=L//2-2*r
EPS=L//50
U0=70*L//100
R0=625*L//1000
BCAP=114*L//100
SCAP=104*L//100
B_COEFF = (15, 20, 25, 30, 35, 40, 45, 50, 60, 80)
B_TANGENTS = (0, 15, 30, 50, 75, 100, 150, 200, 250)
S_COEFF = (10, 15, 20, 25, 30, 35, 40)
S_LIMITS = (0, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170, 180, 190, 200, 210, 220, 230, 240, 250, 260, 270, 280, 290, 300, 310, 320, 340, 360, 380, 400, 440, 480, 600)
B_INTERCEPT = (
    (4036, 5279, 6466, 7595, 8663, 8139, 7439, 6739, 5339, 2539) ,
    (6737, 7972, 9147, 10263, 11315, 11603, 10903, 10203, 8803, 6003) ,
    (9437, 10662, 11826, 12927, 13961, 14851, 14151, 13452, 12054, 9257) ,
    (13035, 14247, 15393, 16472, 17478, 18393, 18239, 17540, 16144, 13351) ,
    (17530, 18721, 19841, 20888, 21855, 22717, 22985, 22291, 20891, 18091) ,
    (22019, 23186, 24275, 25284, 26200, 26995, 26357, 25657, 24257, 21457) ,
    (30974, 32077, 33082, 33980, 34095, 33395, 32695, 31995, 30595, 27795) ,
    (39877, 40873, 41734, 41120, 40420, 39720, 39020, 38320, 36920, 34120) ,
    (48654, 48845, 48145, 47445, 46745, 46045, 45345, 44645, 43245, 40445) ,
)
S_INTERCEPT = (
    (7265, 7268, 7272, 7277, 7281, 7286, 7291, 7297, 7303, 7309, 7316, 7323, 7330, 7337, 7345, 7353, 7362, 7371, 7380, 7389, 7399, 7409, 7419, 7430, 7441, 7452, 7464, 7476, 7488, 7501, 7514, 7527, 7541, 7569, 7599, 7630, 7662, 7731, 7806, 8064) ,
    (10964, 10973, 10982, 10992, 11003, 11014, 11026, 11039, 11053, 11068, 11083, 11100, 11117, 11135, 11153, 11173, 11193, 11214, 11236, 11259, 11282, 11307, 11332, 11358, 11385, 11413, 11442, 11471, 11502, 11533, 11566, 11599, 11633, 11704, 11779, 11858, 11941, 12120, 12318, 12998) ,
    (14721, 14736, 14753, 14772, 14792, 14813, 14837, 14861, 14888, 14916, 14945, 14977, 15009, 15044, 15080, 15118, 15158, 15199, 15243, 15288, 15335, 15384, 15435, 15487, 15542, 15599, 15659, 15720, 15784, 15850, 15919, 15990, 16064, 16222, 16395, 16586, 16778, 17128, 17440, 18196) ,
    (18534, 18559, 18587, 18618, 18652, 18688, 18728, 18770, 18816, 18864, 18916, 18971, 19029, 19091, 19156, 19225, 19298, 19375, 19456, 19542, 19633, 19729, 19832, 19943, 20066, 20214, 20358, 20497, 20632, 20762, 20891, 21015, 21132, 21362, 21577, 21785, 21975, 22325, 22640, 23394) ,
    (22405, 22444, 22488, 22537, 22592, 22651, 22716, 22787, 22864, 22947, 23037, 23135, 23241, 23357, 23518, 23715, 23909, 24094, 24278, 24456, 24624, 24792, 24955, 25113, 25266, 25414, 25557, 25695, 25828, 25956, 26091, 26213, 26327, 26557, 26771, 26985, 27171, 27525, 27840, 28593) ,
    (26337, 26398, 26468, 26548, 26638, 26739, 26917, 27162, 27400, 27634, 27862, 28085, 28304, 28515, 28716, 28914, 29109, 29294, 29477, 29655, 29821, 29990, 30154, 30313, 30466, 30614, 30757, 30895, 31026, 31155, 31291, 31412, 31525, 31753, 31970, 32184, 32368, 32725, 33040, 33791) ,
    (30497, 30782, 31061, 31336, 31601, 31861, 32116, 32362, 32600, 32833, 33061, 33284, 33504, 33714, 33915, 34114, 34308, 34494, 34676, 34855, 35021, 35188, 35354, 35512, 35666, 35814, 35957, 36094, 36224, 36355, 36491, 36612, 36725, 36950, 37170, 37384, 37566, 37925, 38240, 38989) ,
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


THRESHOLDS=tuple(i*(L//1000) for i in (315,305,325,320,310,300,295,285,275,265,255))
KS=tuple(k*(L//1000) for k in B_TANGENTS)
YS=tuple(U0-rootdown(U0*(U0-2*k)) for k in KS)
LINES=tuple(tuple((g,c*(L//1000)) for c,g in zip(row,B_COEFF)) for row in B_INTERCEPT)


def basis_profile(alpha):
    a=alpha-L
    return [max(g*a+c for g,c in row)//1000 for row in LINES]


def sign_floor(lo,hi,z,phase):
    # Sign argument with the last squared weight multiplied by z.
    # nl,nh bound its norm squared.  No sampled grid is assumed.
    a,b,c,e=lo
    A,B,C,E=hi
    nl,nh=sorted((L+(z-1)*e,L+(z-1)*E))
    need(z in (0,1,3) and 0<nl<=nh and A>=B and 2*A<=nh+B,"sign spectrum")
    mult=(1,1,1,z)
    ds=var=0
    for i in range(4):
        for j in range(i+1,4):
            ds+=mult[j]*max(0,lo[i]-hi[j])**2
            var+=mult[j]*hi[i]*hi[j]*(hi[i]-lo[j])**2
    lam=max((a*a+b*b+c*c+z*e*e)//nh,(nl+ds//nh)//(3+z))
    omega=rootup(up(var,nl*nl))
    top=up(A*(nh-A+B),nh)
    rho=min(top,up(L-e-lam-z*e*max(0,c-E)//nh,2)) if phase else top
    joint=up(top+rho,2)
    need(0<=rho<=joint<=top and joint>0,"joint sign cap")
    alpha=min(SCAP,(lam*L+R0*(joint-rho))//joint)
    for i,q in enumerate(S_LIMITS):
        if q*joint>=1000*omega:
            return nl*nl*max(0,max(g*alpha//1000-row[i]*(L//1000000)
                              for g,row in zip(S_COEFF,S_INTERCEPT)))//(L*L)
    return 0


def fourth_rule(last=3):
    # Each even coefficient (z_i^4 or z_i^2 z_j^2) has to be exact.
    nodes=[(2,(1,1,1,0)),(1,(1,1,1,last))]
    for i in range(3):
        nodes.append((6,tuple(int(i==j) for j in range(4))))
    for i in range(4):
        for j in range(i,4):
            need(sum(w*x[i]*x[j] for w,x in nodes)==3*(1+2*int(i==j)),
                 "fourth coefficient "+str((i,j)))
    return 10


def estimate(lo,hi,phase=True,multi=True,signs=True,fourth=True):
    a,b,c,e=lo
    A,B,C,E=hi
    s1=min(A,L//4+up(sum(max((x-L//4)**2,(y-L//4)**2)
                                for x,y in zip(lo,hi)),L))
    budget=L//6-r+up(b0*s1,L)
    if budget<0:return 1,-budget
    charge=sign_floor(lo,hi,1,phase) if signs else 0
    fourth_charge=0
    if signs and fourth:
        fourth_charge=(2*sign_floor(lo,hi,0,phase)+sign_floor(lo,hi,3,phase))//3
    def price(coeff):
        # Both decompositions give the same fourth order moment tensor.
        common=sum(2*t*t*x for t,x in zip(lo[:3],coeff[:3]))//(L*L)
        return common+max(charge+2*e*e*coeff[3]//(L*L),fourth_charge)-budget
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
    value=price(first)
    if value>0 or not multi:return 2,value
    # All marginal directions, with a common scalar threshold.
    for m in THRESHOLDS:
        paid=[]
        for t,row,plain in zip(lo,profiles,base):
            pay=plain
            if 4*t>=3*A:
                extra=max(v+k-up(y*m,t) for k,y,v in zip(KS,YS,row))
                pay=max(plain,min(EPS,extra))
            paid.append(pay)
        value=price(paid)-up(3*(L//3-m)**2,L)
        if value>0:return 3,value
    return 4,value


def weights(phase=True,multi=True,signs=True,fourth=True):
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
        why,v=estimate(lo,hi,phase,multi,signs,fourth)
        if v>0:
            counts[why]+=1
            depth=max(depth,j)
            worst=min(worst,v)
            continue
        if j>=60:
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
    need(P>F(93,125),"strict improvement")
    print("PASS fourth moment coefficients",fourth_rule(),flush=True)
    out=tables()
    print("PASS fourth profiles basis=%d signs=%d leaves=%d depth=%d trials=%d"%out,flush=True)
    n,k,s,c=weights()
    print("PASS p4>%s fourth leaves=%d depth=%d lower=%s orders/budget/top/multi="%
          (P,n,k,decimal(F(s,L),15)),c,flush=True)


def point(w,**kwargs):
    need(sum(w)==1000 and min(w)>=0 and max(w)<=500 and list(w)==sorted(w,reverse=True),
         "bad weight point")
    x=[i*(L//1000) for i in w]
    _,m=estimate(x,x,**kwargs)
    need(m>0,"no strict certificate at "+str(w)+"/1000")


def tampers():
    w=(292,292,279,137)
    q=(330,320,240,110)
    point(w);point(q)
    reject_change("fourth alter last squared coordinate",fourth_rule,2)
    reject_change("fourth delete alternative quadrature",point,w,fourth=False)
    reject_change("fourth discard both sign charges",point,w,signs=False)
    reject_change("fourth ignore second phase",point,q,phase=False)
    reject_change("fourth raise basis supports",tables,mod_basis=3000)
    reject_change("fourth raise sign supports",tables,mod_sign=2000)


if __name__=="__main__":
    certify()
    tampers()
