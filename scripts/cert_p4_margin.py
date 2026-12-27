"""Simultaneous use of the first Schmidt row and its two minor relations.
See MARGIN4.md for the new matrix inequality and FOURTH4.md for the quadrature.
All constants below are *proposals*. Every entry is proved before use.
"""
from exact import F, need, decimal, reject_change
from math import isqrt

P=F(373,500)
L=3*10**15
p=373*L//500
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
    (3968, 5188, 6352, 7458, 8502, 7962, 7262, 6562, 5162, 2362) ,
    (6675, 7887, 9040, 10133, 11161, 11378, 10678, 9978, 8578, 5778) ,
    (9382, 10584, 11725, 12803, 13813, 14636, 13938, 13240, 11844, 9052) ,
    (12989, 14177, 15300, 16357, 17340, 18231, 18022, 17323, 15925, 13130) ,
    (17494, 18662, 19760, 20784, 21727, 22566, 22778, 22085, 20698, 17898) ,
    (21994, 23138, 24205, 25191, 26085, 26856, 26404, 25704, 24304, 21504) ,
    (30972, 32052, 33034, 33911, 34177, 33477, 32777, 32077, 30677, 27877) ,
    (39897, 40871, 41711, 41250, 40550, 39850, 39150, 38450, 37050, 34250) ,
    (48698, 49008, 48308, 47608, 46908, 46208, 45508, 44808, 43408, 40608) ,
)
S_INTERCEPT = (
    (7310, 7314, 7318, 7322, 7327, 7332, 7337, 7343, 7349, 7355, 7362, 7369, 7376, 7383, 7391, 7400, 7408, 7417, 7426, 7436, 7445, 7456, 7466, 7477, 7488, 7500, 7512, 7524, 7536, 7549, 7562, 7576, 7589, 7618, 7648, 7680, 7712, 7782, 7858, 8120) ,
    (11032, 11041, 11050, 11060, 11071, 11083, 11095, 11108, 11122, 11137, 11153, 11169, 11187, 11205, 11224, 11243, 11264, 11285, 11307, 11330, 11354, 11379, 11405, 11431, 11458, 11487, 11516, 11546, 11577, 11608, 11641, 11675, 11710, 11782, 11858, 11938, 12023, 12205, 12406, 13082) ,
    (14812, 14828, 14845, 14863, 14884, 14906, 14929, 14954, 14981, 15009, 15039, 15071, 15104, 15139, 15176, 15214, 15254, 15296, 15340, 15386, 15434, 15484, 15535, 15589, 15645, 15703, 15763, 15826, 15891, 15958, 16029, 16102, 16178, 16340, 16517, 16712, 16900, 17244, 17548, 18274) ,
    (18648, 18674, 18702, 18733, 18767, 18804, 18844, 18887, 18933, 18983, 19035, 19091, 19150, 19213, 19279, 19349, 19423, 19502, 19585, 19673, 19766, 19865, 19971, 20087, 20225, 20370, 20512, 20647, 20781, 20911, 21033, 21156, 21275, 21495, 21708, 21907, 22093, 22443, 22744, 23471) ,
    (22542, 22582, 22627, 22676, 22731, 22792, 22858, 22930, 23008, 23093, 23185, 23285, 23394, 23514, 23703, 23899, 24090, 24274, 24454, 24628, 24796, 24958, 25117, 25275, 25421, 25568, 25709, 25846, 25978, 26111, 26227, 26353, 26475, 26692, 26903, 27103, 27288, 27641, 27941, 28671) ,
    (26498, 26560, 26631, 26712, 26804, 26907, 27117, 27365, 27602, 27834, 28059, 28281, 28489, 28698, 28902, 29098, 29289, 29474, 29654, 29828, 29995, 30154, 30317, 30475, 30619, 30768, 30908, 31046, 31175, 31311, 31426, 31551, 31675, 31892, 32099, 32299, 32483, 32841, 33138, 33871) ,
    (30714, 30998, 31274, 31546, 31810, 32067, 32314, 32564, 32802, 33034, 33258, 33481, 33689, 33897, 34102, 34298, 34489, 34673, 34854, 35028, 35194, 35352, 35517, 35674, 35817, 35968, 36107, 36246, 36374, 36511, 36626, 36750, 36875, 37092, 37295, 37496, 37683, 38040, 38335, 39071) ,
)
X_COEFF = (1000,1030,1080,1150)
X_INTERCEPT = (
  (
     (3903, 5123, 6287, 7393, 8437, 7897, 7197, 6497, 5097, 2297) ,
     (12325, 12825, 13249, 13655, 13069, 12369, 11669, 10969, 9569, 6769) ,
     (14806, 15213, 15619, 16025, 16431, 16376, 15678, 14980, 13585, 10795) ,
     (17966, 18368, 18765, 19162, 19559, 19653, 18955, 18258, 16862, 14072) ,
     (21878, 22274, 22671, 23068, 23465, 23740, 23052, 22354, 20959, 18169) ,
     (25784, 26181, 26578, 26975, 27366, 27039, 26339, 25639, 24239, 21439) ,
     (33596, 33993, 34390, 34780, 34112, 33412, 32712, 32012, 30612, 27812) ,
     (41408, 41805, 41885, 41185, 40485, 39785, 39085, 38385, 36985, 34185) ,
     (49221, 48943, 48243, 47543, 46843, 46143, 45443, 44743, 43343, 40543) ,
  ),
  (
     (3903, 5123, 6287, 7393, 8437, 7897, 7197, 6497, 5097, 2297) ,
     (11163, 11676, 12190, 12697, 12967, 12269, 11571, 10873, 9476, 6682) ,
     (13592, 14098, 14604, 15111, 15617, 15820, 15231, 14538, 13150, 10350) ,
     (16810, 17317, 17823, 18329, 18836, 19221, 18707, 18014, 16628, 13847) ,
     (20833, 21340, 21846, 22352, 22859, 23330, 22912, 22219, 20833, 18056) ,
     (24856, 25363, 25869, 26375, 26881, 27039, 26339, 25639, 24239, 21439) ,
     (32903, 33409, 33915, 34415, 34112, 33412, 32712, 32012, 30612, 27812) ,
     (40949, 41455, 41885, 41185, 40485, 39785, 39085, 38385, 36985, 34185) ,
     (48995, 48943, 48243, 47543, 46843, 46143, 45443, 44743, 43343, 40543) ,
  ),
  (
     (3903, 5123, 6287, 7393, 8437, 7897, 7197, 6497, 5097, 2297) ,
     (9495, 10163, 10824, 11484, 12144, 12234, 11536, 10838, 9441, 6648) ,
     (12009, 12669, 13329, 13989, 14649, 15309, 15098, 14404, 13013, 10226) ,
     (15349, 16009, 16669, 17330, 17990, 18637, 18571, 17875, 16475, 13675) ,
     (19525, 20185, 20845, 21505, 22165, 22772, 22847, 22149, 20749, 17949) ,
     (23700, 24360, 25021, 25681, 26335, 26902, 26339, 25639, 24239, 21439) ,
     (32051, 32712, 33372, 34024, 34112, 33412, 32712, 32012, 30612, 27812) ,
     (40403, 41063, 41713, 41185, 40485, 39785, 39085, 38385, 36985, 34185) ,
     (48754, 48943, 48243, 47543, 46843, 46143, 45443, 44743, 43343, 40543) ,
  ),
  (
     (3903, 5123, 6287, 7393, 8437, 7897, 7197, 6497, 5097, 2297) ,
     (7901, 8757, 9614, 10470, 11326, 12152, 11485, 10787, 9391, 6599) ,
     (10501, 11357, 12214, 13070, 13923, 14740, 14906, 14209, 12814, 10022) ,
     (13968, 14824, 15681, 16537, 17386, 18190, 18406, 17708, 16311, 13519) ,
     (18301, 19158, 20014, 20869, 21707, 22502, 22776, 22078, 20681, 17886) ,
     (22635, 23491, 24348, 25198, 26025, 26791, 26339, 25639, 24239, 21439) ,
     (31302, 32159, 33010, 33846, 34112, 33412, 32712, 32012, 30612, 27812) ,
     (39969, 40822, 41646, 41185, 40485, 39785, 39085, 38385, 36985, 34185) ,
     (48634, 48943, 48243, 47543, 46843, 46143, 45443, 44743, 43343, 40543) ,
  ),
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


def tables(mod_basis=0,mod_sign=0,mod_row=0):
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
            basis.append((k,g,(w+mod_basis)*(L//1000),0))
    need(len(X_COEFF)==len(X_INTERCEPT) and all(1000<=t<=1333 for t in X_COEFF),
         "row ratios")
    for theta,table in zip(X_COEFF,X_INTERCEPT):
        need(len(table)==len(B_TANGENTS),"row parameters")
        for k,row,base in zip(B_TANGENTS,table,B_INTERCEPT):
            need(len(row)==len(B_COEFF),"row dimensions")
            for g,w,b in zip(B_COEFF,row,base):
                if w+mod_row>b:
                    basis.append((k,g,(w+mod_row)*(L//1000),theta))
    sign=[]
    for g,row in zip(S_COEFF,S_INTERCEPT):
        need(g>=0 and len(row)==len(S_LIMITS),"sign dimensions")
        for q,w in zip(S_LIMITS,row):
            need(q>=0,"sign limit")
            sign.append((q,g,(w-mod_sign)*(L//1000)))
    # Tail u<=1/2. Use D1>=1, both capped arguments at their maxima.
    need(all(1000*(L//4-r)>g*(BCAP-L)+w for k,g,w,t in basis),"basis tail")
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
        # D1 is always valid when 4*t_i>=3*t_max. At small deficit
        # strengthen it by the row identity for every applicable ratio.
        row_bounds={0:D1}
        def improve():
            H=rootdown(ul*vl)
            J=2*(ul+rootdown(ul*zl)-L)
            ab=rootup(up(uh*L*L,vl))
            cblo=rootdown(zl*L*L//vh)
            cbhi=rootup(up(zh*L*L,vl))
            XZ=rootup((p-ul)*(p-zl))
            neg=p-H+rootup((p-ul)*(p-vl))
            # n=2(1+ell), loss is rounded up before subtracting.
            for theta in X_COEFF:row_bounds[theta]=D1
            for n in (2,3,4,5,6,8,10,14):
                raw=J+n*H
                cap=max(abs(2*L-n*cblo),abs(2*L-n*cbhi))
                loss=up(max(0,n*ab-2*L)*(p-ul)+cap*XZ,L)+(n-2)*neg
                need(loss>=0,"row penalty")
                for theta in X_COEFF:
                    row_bounds[theta]=max(row_bounds[theta],(1000*raw-theta*loss)//2000)
        for k,g,w,t in bs:
            bad=dh>=EPS and 1000*max(delta,EPS)+k*D1<g*(BCAP-L)+w
            if not bad and delta<EPS:
                lhs=g*(min(BCAP,E)-L)+w-1000*delta
                if k*D1<lhs:
                    if t not in row_bounds:improve()
                    bad=k*row_bounds[t]<lhs
            if bad:B.append((k,g,w,t))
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


X_LINES=tuple(tuple(tuple((g,max(c,h)*(L//1000)) for c,h,g in zip(row,regular,B_COEFF))
                    for row,regular in zip(table,B_INTERCEPT)) for table in X_INTERCEPT)


def basis_profile(alpha,t,T,extra,all_k):
    a=alpha-L
    rows=LINES
    if extra:
        for theta,table in zip(X_COEFF,X_LINES):
            if theta*t>=1000*T:
                rows=table
                break
    if not all_k:rows=rows[:1]
    return [max(g*a+c for g,c in row)//1000 for row in rows]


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


def estimate(lo,hi,phase=True,multi=True,signs=True,fourth=True,extra=True):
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
        profiles.append(basis_profile(min(BCAP,effective),lo[i],hi[j] if i else lo[0],extra,i==0 or 4*lo[i]>=3*A))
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


def weights(phase=True,multi=True,signs=True,fourth=True,extra=True):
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
        why,v=estimate(lo,hi,phase,multi,signs,fourth,extra)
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
    need(P>F(149,200),"strict improvement")
    print("PASS fourth moment coefficients",fourth_rule(),flush=True)
    out=tables()
    print("PASS row profiles basis=%d signs=%d leaves=%d depth=%d trials=%d"%out,flush=True)
    n,k,s,c=weights()
    print("PASS p4>%s row leaves=%d depth=%d lower=%s orders/budget/top/multi="%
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
    reject_change("row remove simultaneous estimate",point,w,extra=False)
    reject_change("row raise intercept",tables,mod_row=3000)
    reject_change("row alter last squared coordinate",fourth_rule,2)
    reject_change("row delete alternative quadrature",point,w,fourth=False)
    reject_change("row discard both sign charges",point,w,signs=False)
    reject_change("row ignore second phase",point,q,phase=False)
    reject_change("row raise basis supports",tables,mod_basis=3000)
    reject_change("row raise sign supports",tables,mod_sign=2000)


if __name__=="__main__":
    certify()
    tampers()

