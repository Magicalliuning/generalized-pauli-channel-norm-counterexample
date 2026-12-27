"""A rank-four projection whose maximum product overlap is exactly 4/5.
Integer coefficient identities over Z[omega] and rational scalar checks.
"""
from exact import F, need, reject_change

# Polynomials in a,b,c,d and their four formal conjugates.
# A sorted tuple is a monomial and (r,s) is r+s*omega, omega^2+omega+1=0.
def add(*items):
    out={}
    for p in items:
        for m,(a,b) in p.items():
            c,d=out.get(m,(0,0))
            out[m]=(a+c,b+d)
    return {m:v for m,v in out.items() if v!=(0,0)}


def mul(*items):
    p={(): (1,0)}
    for t in items:
        q={}
        for m,(a,b) in p.items():
            for n,(c,d) in t.items():
                l=tuple(sorted(m+n))
                h,k=q.get(l,(0,0))
                q[l]=(h+a*c-b*d,k+a*d+b*c-b*d)
        p={m:v for m,v in q.items() if v!=(0,0)}
    return p


def scale(t,p):
    return mul({(): (t,0)},p)


def star(p):
    return {tuple(sorted((i+4)%8 for i in m)):(r-s,-s) for m,(r,s) in p.items()}


def norm2(p):
    return mul(p,star(p))


def algebra(reverse=-1,pure=1):
    a,b,c,d=variables=[{(i,):(1,0)} for i in range(4)]
    w=[{():v} for v in ((1,0),(0,1),(-1,-1))]
    N=[[add(mul(w[i],a),mul(w[-i%3],b)) if j==i else (c if (j-i)%3==1 else d)
        for j in range(3)] for i in range(3)]
    A=add(norm2(a),norm2(b))
    B=add(norm2(c),norm2(d))
    S=add(A,B)
    frob=add(*(norm2(m) for row in N for m in row))
    need(frob==scale(3,S),'Weyl normalization')
    def cofactor(i,j):
        r,s=(i+1)%3,(i+2)%3
        u,v=(j+1)%3,(j+2)%3
        return add(mul(N[r][u],N[s][v]),scale(-1,mul(N[r][v],N[s][u])))
    det=add(*(mul(N[0][i],cofactor(0,i)) for i in range(3)))
    need(det==scale(pure,add(*(mul(z,z,z) for z in variables))),'cubic determinant')
    adj=add(*(norm2(cofactor(i,j)) for i in range(3) for j in range(3)))
    wedge=add(mul(a,b),scale(reverse,mul(c,d)))
    rhs=scale(3,add(mul(S,S),scale(-1,mul(A,B)),scale(-1,norm2(wedge))))
    need(adj==rhs,'compound identity')
    return len(frob),len(det),len(adj)


def projector(off=-1,imag_square=11,pt_sign=-1):
    # Entrywise proof for 3P, including a separate equality calculation.
    def at(i,j,k,l):
        if i==j and k==l:return 3*int(i==k)+off
        if (j-i)%3==(l-k)%3!=0:return 1
        return 0
    Q=[[at(i,j,k,l) for k in range(3) for l in range(3)] for i in range(3) for j in range(3)]
    need(sum(Q[i][i] for i in range(9))==12,'rank projection')
    for i in range(9):
        for j in range(9):
            need(Q[i][j]==Q[j][i] and sum(Q[i][k]*Q[k][j] for k in range(9))==3*Q[i][j],
                 'projection equation')
    block=((2,1,1),(1,1,pt_sign),(1,pt_sign,1))
    for h in range(3):
        sub=[((h+i)%3,(h-i)%3) for i in range(3)]
        for r0,(i,j) in enumerate(sub):
            for k in range(3):
                for l in range(3):
                    value=block[r0][sub.index((k,l))] if (k,l) in sub else 0
                    need(at(i,l,k,j)==value,'partial transpose blocks')
    for t in range(4):
        x,y,z=block
        det=((t-x[0])*((t-y[1])*(t-z[2])-y[2]*z[1])
             -x[1]*(y[0]*(t-z[2])+y[2]*z[0])
             -x[2]*(y[0]*z[1]+z[0]*(t-y[1])))
        need(det==(t-2)*(t*t-2*t-2),'PT characteristic')
    # v=(6,1+i sqrt(11),1+i sqrt(11)).  Work over Z[i sqrt(11)].
    h=imag_square
    v=((6,0),(1,1),(1,1))
    unit=sum(a*a+h*b*b for a,b in v)
    prod=[(a*c-h*b*d,a*d+b*c) for a,b in v for c,d in v]
    value=sum(Q[i][j]*(a*c+h*b*d) for i,(a,b) in enumerate(prod)
              for j,(c,d) in enumerate(prod))
    need(5*value==12*unit*unit and unit>0,'exact saturating product')
    return value,3*unit*unit


def inequalities(t=F(4,5),cut=F(2,15),cap=F(4,15),slope=F(9,2)):
    h0=F(1,2)
    c=F(18,125)
    d=F(36,5)
    need(h0<t<1 and t<F(5,6),'threshold')
    for delta in (F(0),F(1)):
        need(27*(t**3-t*t+t*(h0+delta)/3)==c+d*delta,'determinant reduction')
    need(c+d/8>=1,'nonnegative cosine tail')
    need(0<cut<h0 and 0<cap<h0,'angle domain')
    need(c+(d-1)*cut**2>=F(1,4),'mass tail')
    need(c+d*(F(1,4)-cut**2)*cap**2>=F(1,4),'angular tail')
    need(d>=2 and 4*cap**2<3,'coarse loss')
    need(slope>=3+2*F(3,4),'cubic tangent')
    # The remainder in the sine-free radial inequality is a square.
    for i in range(4):
        t0=F(i,6)
        need(t0**3-F(1,8)+F(3,4)*(F(1,4)-t0*t0)==
             (t0-F(1,2))**2*(t0+F(1,4)),'radial loss')
    # In the small box, coefficient of the two nonnegative imbalance terms.
    mn=h0-cut;mx=h0+cut
    S=F(1,4)+3*cut**2
    low=1+(1-2*cap**2)*mn/mx
    first=d*low-slope*S/(mn*mn)
    second=d*(1-cap*cap)-F(3,2)*(1+3*cap)
    need(min(first,second)>0,'balanced coefficients')
    for i in range(4):
        h=F(i,3)
        left=c+d*h*h/4-(1+3*h-4*h**3)/8
        need(left==(h-F(1,10))**2*(F(19,10)+h/2),'sharp cubic')
    # Degree <=4 in x and <=2 in the remaining variables.
    for x in range(5):
        a=h0+x;b=h0-x
        need(a**3+b**3==F(1,4)+3*x*x,'mass cubes')
        for u in map(F,range(3)):
            for v in map(F,range(3)):
                e=a*a/4-u*u;f=b*b/4-v*v
                need(a*a+b*b-2*(u*u+v*v)==F(1,4)+x*x+2*(e+f),'coarse Cauchy')
                for y in map(F,range(3)):
                    delta=h0-a*b-u*u-v*v+2*u*v*(2*y-1)
                    formula=x*x+a*b*y+e+f+(1-2*y)*(a*b/2-2*u*v)
                    need(delta==formula,'phase split')
                    need(2*a*b*(a*b/2-2*u*v)-2*(b*b*e+a*a*f)==
                         2*(b*u-a*v)**2,'weighted AM-GM')
    return first,second


def certify():
    print("PASS Weyl exact polynomial normalization determinant adjugate monomials",*algebra())
    n,m=projector()
    print("PASS Weyl full 9x9 projection and PT, product overlap %d/%d = %s"%(n,m,F(n,m)))
    u,v=inequalities()
    print("PASS Weyl coefficient margins",u,v)
    print("PASS p_max(P_W)=4/5 < 5/6, PT minimum (1-sqrt(3))/3")


def tampers():
    reject_change("Weyl flip mixed term",algebra,reverse=1)
    reject_change("Weyl change cubic",algebra,pure=2)
    reject_change("Weyl diagonal sign",projector,off=1)
    reject_change("Weyl alter PT block",projector,pt_sign=1)
    reject_change("Weyl move equality product",projector,imag_square=10)
    reject_change("Weyl lower maximum",inequalities,t=F(799,1000))
    reject_change("Weyl shorten mass cutoff",inequalities,cut=F(1,8))
    reject_change("Weyl weaken tangent",inequalities,slope=F(4))


if __name__=='__main__':
    certify()
    tampers()
