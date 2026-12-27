"""Universal product overlap via the symmetric-square kernel. See MINORS4.md.
The three closed-box tests are separate and all arithmetic is rational.
"""
from exact import F, need, lower, upper, decimal, reject_change
from cert_rows import divide

P=F(37,50)
G=F(3,100)
H=F(11,500)
K=F(887,10000)
C=F(27,10)
D0=F(1,100)
E0=F(1,10)
ZERO,ONE,HALF,THREEHALF=F(0),F(1),F(1,2),F(3,2)


def envelopes(p,g,h,k,c):
    r=p*(1-p)
    b=HALF-2*r
    need(HALF<p<1 and 0<g and 0<h<g and b+2*h>=4*g, "monotone f")
    need(r>F(1,6) and 0<E0<9*r-THREEHALF, "perspective minimum and D monotonicity")
    need(c>0 and 2*lower(THREEHALF)>c*(upper(r+D0)+upper(r)), "square root chord")
    need(b+2*h-2*g-c*D0<k, "large sign deficit")
    need(F(1,4)-r>max(D0,g-h), "small u tail")
    return r,b


def cover(kind,p=P,g=G,h=H,k=K,c=C,phase=True,charge=True):
    r,b=envelopes(p,g,h,k,c)
    def f(x):
        return (b+2*h)*x-2*g*x*x
    def test(D,delta):
        # Universal lower bound after eliminating the top Takagi weight t.
        E=min(E0,2*max(ZERO,delta-g+h)) if charge else ZERO
        return 4*r*(THREEHALF*D*D+E)-(D+k)**2
    need(test(ONE,F(1,4)-r)>0 or kind!='top', "small u top tail")
    def cell(ul,uh,zl,zh):
        vl=max(zl,(1-uh)/2,1-uh-zh)
        vh=min(uh,1-ul-zl)
        if vl>vh:
            return 'order',ONE
        need(vl>0 and 0<=zl<=zh<=F(1,4) and HALF<=ul<=uh<=p,"cell bounds")
        delta=uh*(1-uh)+vl*zl-r
        if kind=='basis' and delta>g-h:
            return 'basis tail',delta-g+h
        if kind=='sign' and delta>D0:
            return 'sign tail',delta-D0
        if kind=='top':
            D=p+(1-p)*max(ONE,lower(ul/vh))
            slack=test(D,delta)
            if slack>0:
                return 'top',slack
        # Y is bounded using orthogonality of the other diagonal rows.
        # u(p-u) decreases for u>=1/2; z(p-z) increases for z<=1/4.
        ax=upper(ul*(p-ul))
        cz=upper(zh*(p-zh))
        y2=min(p-vl,(ax+cz)**2/vl)
        rhs=p+upper((p-ul)*(p-vl+3*y2))
        R=min(ONE,rhs/lower(ul*vl)-1) if phase else ONE
        need(0<=R<=1,"phase quotient")
        if kind=='top':
            if R<1:
                return 'phase',1-R
            return 'top',slack
        if kind=='basis':
            return 'basis',delta-g*R+h
        need(kind=='sign',"unknown test")
        # alpha <= R+L sqrt(alpha(1-alpha)); use the larger quadratic root.
        L=((uh-vl)*upper(p-ul)+upper(uh)*cz)/(lower(ul)*vl)
        a=min(ONE,(2*R+L*L+L*upper(L*L+4*R*(1-R)))/(2*(1+L*L)))
        return 'sign',k+c*delta-f(a)
    return divide(cell,(HALF,p,ZERO,F(1,4)),56)


def certify():
    for kind in ('basis','sign','top'):
        n,d,w,why=cover(kind)
        print('PASS minors',kind,'boxes',n,'depth',d,'slack>=',decimal(w,18),why,flush=True)
    print('PASS p_max(P4)>%s g=%s h=%s kappa=%s c=%s'%(P,G,H,K,C))


def tampers():
    reject_change('minors drop phase',cover,'basis',phase=False)
    reject_change('minors increase sign deficit demand',cover,'sign',k=F(17,200))
    reject_change('minors raise top threshold',cover,'top',k=F(23,250))
    reject_change('minors delete top excess',cover,'top',charge=False)
    reject_change('minors increase p to 3/4',cover,'sign',p=F(3,4))


if __name__=='__main__':
    certify()
    tampers()
