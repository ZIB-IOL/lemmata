"""Reproduce the finite-precision checks in the manuscript. Python 3 and mpmath."""
import math
from mpmath import mp

mp.dps = 85

def parameters(p, a, beta):
    q = p / (p-1)
    c = (beta / (2-beta+beta/p)) ** (1/q)
    k = 2*c**(2-q)*(1-c**q/p)
    return q, c, k, a-2/p

def scaled(u, y, p, a, beta, rule, ctx=mp):
    q, _, _, m = parameters(p, a, beta)
    h = -ctx.log1p(y**q*u)/p
    b = ctx.exp(h)
    A = 1+ctx.expm1(h)/u
    D = y**(q-1)*b+y*u**m
    scale = u**m
    if rule == "SS" or a == 2:
        coeff = beta*(A+y*D)/(D*D + A*A*u**(2-2/p))
    else:
        coeff = (A+y*D)/(D*D)
        for _ in range(9 if ctx is mp else 3):
            rad = 1-scale*coeff*A
            f = D*D*coeff-y*D-A*rad**(a-1)
            df = D*D+(a-1)*scale*A*A*rad**(a-2)
            coeff -= f/df
    gamma = scale*coeff
    assert 0 < gamma < 1
    rad = 1-gamma*A
    return u*rad, (coeff*D-y)/rad**(a-1/p), gamma

def original(u, y, p, a, beta, rule):
    q = p/(p-1)
    w = y*u**(a-1/p)
    grad = (-2*u**(a-1), 2*w)
    norm = (abs(grad[0])**q+abs(grad[1])**q)**(1/q)
    v = tuple(-mp.sign(z)*(abs(z)/norm)**(q-1) for z in grad)
    d1, d2 = v[0]-(1-u), v[1]-w
    def derivative(g):
        return -2*d1*(u-g*d1)**(a-1)+2*d2*(w+g*d2)
    if rule == "ELS":
        lo, hi = mp.mpf(0), mp.mpf(1)
        assert derivative(lo) < 0 < derivative(hi)
        for _ in range(275):
            mid = (lo+hi)/2
            if derivative(mid) < 0:
                lo = mid
            else:
                hi = mid
        gamma = (lo+hi)/2
    else:
        norm2 = d1*d1+d2*d2
        gamma = min(1, -(grad[0]*d1+grad[1]*d2)/((2/beta)*norm2))
    U, W = u-gamma*d1, w+gamma*d2
    return U, -W/U**(a-1/p), gamma

def independent_checks():
    print("ONE STEP: p a rule beta relative_gamma_error relative_K_error")
    for ps, aa, bs, rule in [("2","3","1","ELS"),("2.5","2","1","ELS"),
            ("3","3.5","1","ELS"),("5","3","1","ELS"),("2.5","3",".25","SS"),
            ("5","2",".5","SS"),("12","3",".25","SS")]:
        p, a, beta = map(mp.mpf, (ps,aa,bs))
        _, c, K, m = parameters(p,a,beta)
        u = mp.mpf("1e-9")
        U, Y, g = scaled(u,c,p,a,beta,rule)
        V, Z, v = original(u,c,p,a,beta,rule)
        err = abs(g/v-1)
        assert err < mp.mpf("1e-46")
        assert abs(U-V)/u < mp.mpf("1e-49") and abs(Y-Z)<mp.mpf("1e-45")
        kerr = abs((u-U)/(K*u**(1+m))-1)
        assert kerr < mp.mpf("2e-8")
        print(ps,aa,rule,bs,mp.nstr(err,5),mp.nstr(kerr,7))

def shooting(p,a,beta,rule,n):
    _, c, K, m = parameters(p,a,beta)
    u0, width = mp.mpf(".025"), mp.mpf(".05")
    def residual(start, report=False):
        u, y = u0,start
        for j in range(1,n+1):
            v, z, _ = scaled(u,y,p,a,beta,rule)
            radial = (u-v)/(K*u**(1+m))
            if not (c-width < z < c+width):
                assert not report
                return (-1)**j*(z-c)
            u,y = v,z
        return (y-c,radial,u) if report else (-1)**n*(y-c)
    lo,hi = c-width,c+width
    assert residual(lo)<0<residual(hi)
    for _ in range(205):
        mid = (lo+hi)/2
        if residual(mid)<0:
            lo=mid
        else:
            hi=mid
    start=(lo+hi)/2
    diff,radial,u=residual(start,report=True)
    print("SHOOT",float(p),float(a),rule,n,"y0",mp.nstr(start,23),
          "terminal_abs_err",mp.nstr(abs(diff),4),"last_K_ratio",mp.nstr(radial,9))
    assert abs(diff)<mp.mpf("1e-25")

def attractive(p,a,beta,rule):
    _,c,K,m=parameters(p,a,beta)
    u,y=.16,c
    for t in range(1,200001):
        u,y,_=scaled(u,y,p,a,beta,rule,math)
    f=2/a*u**a + y*y*u**(2*(a-1/p))
    ratio=f/((2/a)*(m*K*t)**(-a/m))
    print("LONG",p,a,rule,t,"gap_ratio",format(ratio,".8f"),"y/C",format(y/c,".8f"))
    assert abs(ratio-1)<.04

def neutral():
    print("NEUTRAL: coefficient ratio at z=1e-5*C")
    for p in map(mp.mpf,(3,5)):
        beta=2/(p-1)
        q,c,_,_=parameters(p,mp.mpf(2),beta)
        def F(x):
            return beta*x**(1-q)-(1-beta+beta/p)*x
        z=mp.mpf("1e-5")*c
        ratio=(F(F(c+z))-c-z)/(z**3*(4*(q-1)*(2-q)/(3*c*c)))
        print(int(p),mp.nstr(beta,4),mp.nstr(ratio,12))
        assert abs(ratio-1)<mp.mpf(".0001")

def matched_neutral():
    p,a,beta=mp.mpf(3),mp.mpf(3),mp.mpf(1)
    q,c,k,m=parameters(p,a,beta)
    cutoff=(a-1)**(-1/(a-2))
    def normal(r):
        if abs(r)<=cutoff:
            return abs(r)**a
        t=abs(r)-cutoff
        return cutoff**a+a*cutoff**(a-1)*t+a*t*t/2
    def objective(x,w):
        return normal(x)+a*w*w/2
    u=mp.mpf("1e-15")
    for r in ["ELS","SS"]:
        P=lambda y: scaled(u,y,p,a,beta,r)[1]
        center=mp.findroot(lambda y: P(y)-y,c)
        d_ratio=(center-c)/(u*5*c/24)
        slope_ratio=(mp.diff(P,center)+1)/(u*mp.mpf("0.75"))
        assert abs(d_ratio-1)<mp.mpf("0.0002") and abs(slope_ratio-1)<mp.mpf("0.0002")
        print("CENTER",r,"offset_ratio",mp.nstr(d_ratio,10),"derivative_ratio",mp.nstr(slope_ratio,10))
        u0=mp.mpf(".02")
        y0=c+5*c*u0/24
        U,Y,g=scaled(u0,y0,p,a,beta,r)
        w=y0*u0**(a-1/p)
        grad=(-a*u0**(a-1),a*w)
        norm=(abs(grad[0])**q+abs(grad[1])**q)**(1/q)
        b,z=tuple(-mp.sign(t)*(abs(t)/norm)**(q-1) for t in grad)
        d1,d2=b-(1-u0),z-w
        assert 0 < d1 < u0 < cutoff
        if r=="SS":
            direct=-(grad[0]*d1+grad[1]*d2)/(a*(d1*d1+d2*d2))
        else:
            direct=mp.findroot(lambda t: mp.diff(lambda v: objective(u0-v*d1,w+v*d2),t),g)
        assert abs(direct/g-1)<mp.mpf("1e-72")
        print("MATCHED-STEP",r,"global_L",float(a),"rel_gamma_error",mp.nstr(abs(direct/g-1),5))
    for r in ["ELS","SS"]:
        p,a,beta=3.,3.,1.
        _,c,_,_=parameters(p,a,beta)
        u=0.02
        y=c+5*c*u/24
        maxerr=0.
        for _ in range(50000):
            u,y,_=scaled(u,y,p,a,beta,r,math)
            maxerr=max(maxerr,abs(y-c)/u)
        print("MATCHED-RUN",r,50000,"max_abs_y_minus_C_over_u",format(maxerr,".7f"))
        assert maxerr<1

if __name__=="__main__":
    independent_checks()
    shooting(mp.mpf("2.5"),mp.mpf(2),mp.mpf(1),"ELS",80)
    shooting(mp.mpf("2.5"),mp.mpf(3),mp.mpf(".25"),"SS",80)
    neutral()
    attractive(5.,3.,1.,"ELS")
    attractive(12.,3.,.25,"SS")
    matched_neutral()
