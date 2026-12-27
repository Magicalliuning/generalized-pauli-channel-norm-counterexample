"""Product overlap bound, independently of the four ray certifiers.
No local search is used. All intervals are closed and split at rational points.
"""
from exact import F, need, decimal, reject_change

P = F(13,18)
EPS = F(3,250)


def skew(p, eps):
    # If epsilon >= eps, s^2 >= z = 2*m*eps-eps^2. Test f(z) >= 0.
    # f is strictly decreasing where defined since m-l < m.
    l, D = 1-p, 2*p-1
    need(0 < eps < l < D < p < 1, "kernel parameter domain")
    stack = [(l,D,0)]
    n = depth = 0
    while stack:
        x,y,j = stack.pop()
        zlo = 2*x*eps-eps**2
        ua, ub = (y-l)**2-zlo, (p-x)**2-zlo
        c = (x-eps)**2-ua-ub
        if min(ua,ub) < 0 or (c>0 and c*c > 4*ua*ub):
            n += 1
            depth = max(depth,j)
        else:
            need(j < 32, "kernel symmetrization gap not certified")
            mid = (x+y)/2
            stack.extend(((x,mid,j+1),(mid,y,j+1)))
    return n, depth


def trace_bound(p, eps, drop_schur=False, drop_weight=False):
    # u is the smaller row/column mass, h=2-u.
    # D = (2+h/2)/3 minus the least eigenvalue of sigma+tau/2.
    # Need tr sigma*(sigma+tau) > goal.
    l = 1-p
    goal = 8*p-4+2*eps
    def coarse(h):
        return F(4,3)+2*h/3-h*h/6
    need(coarse(F(1)) > goal, "u<=1 tail")
    cap=F(2,5)
    need(coarse(2-2*p)+3*cap**2/2 > goal, "large deviation tail")
    stack=[(F(1),2*p,F(0),cap,0)]
    n=depth=0
    worst=F(100)
    while stack:
        u,v,a,b,j=stack.pop()
        hl,hh=2-v,2-u
        ml,mh=(2+hl/2)/3,(2+hh/2)/3
        need(u > p, "Schur inverse domain")
        row=F(0) if drop_schur else max(F(0), 4-1/(u-p)-1/p)
        deviation=max(a,(row+u)/2-mh)
        # Bound the largest tau eigenvalue and then its purity.
        top=hh if drop_weight else min(hh,(hh-l*(ml-b))/(1-l/2))
        need(top>=0, "upper bound sign")
        pur=min(hh*hh,hh*hh/2+2*max(F(0),top-hl/2)**2)
        lb=3*ml*ml+3*deviation**2/2-pur/4
        # Also exploit the less precise but monotone pairing of h^2 terms.
        lb=max(lb,coarse(hl)+3*deviation**2/2)
        if lb>goal:
            worst=min(worst,lb-goal)
            n+=1
            depth=max(depth,j)
        else:
            need(j<44, "two-sided compression lower bound failed")
            if (v-u)*6 >= b-a:
                m=(u+v)/2
                stack.extend(((u,m,a,b,j+1),(m,v,a,b,j+1)))
            else:
                m=(a+b)/2
                stack.extend(((u,v,a,m,j+1),(u,v,m,b,j+1)))
    return n,depth,worst


def peel_guard(t,p,x):
    need(0<=p<=1 and t>0, "Schur input")
    need(x>=0 and x*(1+t*(1-p))<=1+t, "exact product Schur guard")
    need(x<=1, "identity PSD guard")
    tr=9+4*t-x
    square=9+8*t+4*t*t-2*x*(1+t*p)+x*x
    need(tr>0 and tr*tr>=8*square, "GB residual")
    return tr*tr-8*square


def certify():
    n,d=skew(P,EPS)
    m,e,w=trace_bound(P,EPS)
    print("PASS p_max(P4)>%s kernel boxes=%d depth=%d trace boxes=%d depth=%d margin>=%s"
          % (P,n,d,m,e,decimal(w,18)))
    t=F(10447,10000)
    x=((8*P-4)*t-1)/7
    g=peel_guard(t,P,x)
    print("PASS independent single-product t=%s x=%s GB=%s both PSD guards" % (t,x,g))


def tampers():
    reject_change("p4 cut skew bound", skew, P, F(1,100))
    reject_change("p4 delete row correction",trace_bound,P,EPS,True)
    reject_change("p4 delete weight inequality",trace_bound,P,EPS,False,True)
    t=F(10447,10000)
    x=F(17,10)
    need(x<=1+t*P, "malformed historical weak-guard control")
    reject_change("legacy guard false positive x=17/10",peel_guard,t,P,x)
    reject_change("x>1 on conservative branch",peel_guard,t,P,F(101,100))
    reject_change("oversized product GB endpoint",peel_guard,F(11,10),P,F(1,5))


if __name__=="__main__":
    certify()
    tampers()

