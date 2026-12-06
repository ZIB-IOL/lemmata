"""Exact canonical-entry certificates. Python 3.10+, standard library only.

Every interval endpoint is an arbitrary precision integer in units of 1/scale.
The only transcendental evaluations are root brackets and the atanh series for
log((t+2)/(t+1)). Both are bounded by integer comparisons.
"""
from dataclasses import dataclass
from fractions import Fraction


def ceildiv(a, b):
    return -((-a) // b)


def rootfloor(n, k):
    if n < 2:
        return n
    y = 1 << ceildiv(n.bit_length(), k)
    while True:
        x = ((k - 1) * y + n // y**(k - 1)) // k
        if x >= y:
            return y
        y = x


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int


class Grid:
    def __init__(self, digits):
        self.scale = 10**digits
        self.checked_root_endpoints = 0

    def fraction(self, a, b=1):
        return Interval(a*self.scale//b, ceildiv(a*self.scale, b))

    def add(self, x, y):
        return Interval(x.lo+y.lo, x.hi+y.hi)

    def sub(self, x, y):
        return Interval(x.lo-y.hi, x.hi-y.lo)

    def mul(self, x, y):
        corners = [i*j for i in (x.lo, x.hi) for j in (y.lo, y.hi)]
        return Interval(min(corners)//self.scale, ceildiv(max(corners), self.scale))

    def div(self, x, y):
        assert y.lo > 0
        corners = [(i*self.scale,j) for i in (x.lo, x.hi) for j in (y.lo, y.hi)]
        return Interval(min(a//b for a,b in corners), max(ceildiv(a,b) for a,b in corners))

    def root(self, x, k):
        assert x.lo >= 0 and k >= 2
        ends = []
        for a in (x.lo, x.hi):
            n = a*self.scale**(k-1)
            q = rootfloor(n, k)
            assert q**k <= n < (q+1)**k
            ends.append(q)
            self.checked_root_endpoints += 1
        return Interval(ends[0], ends[1]+1)

    def log_increment(self, t):
        # 2 atanh(1/d). After the first omitted d^(-j), the tail
        # is at most 2 d^(-j)/(1-d^(-2)) <= 3 d^(-j) for d>=3.
        d = 2*t+3
        power, j, lo, hi = d, 1, 0, 0
        while power <= self.scale:
            lo += 2*self.scale//(j*power)
            hi += ceildiv(2*self.scale, j*power)
            power *= d*d
            j += 2
        return Interval(lo, hi + ceildiv(3*self.scale, power))


def check(adaptive):
    steps, digits = (499,260) if adaptive else (998,900)
    g = Grid(digits)
    one, two = g.fraction(1), g.fraction(2)
    u, v, log = one, g.fraction(1,2), g.fraction(0)
    for t in range(steps):
        if adaptive:
            num = g.add(two,log)
            step = g.div(num,g.add(g.fraction(t),num))
        else:
            step = g.fraction(2,t+2)
        complement = g.sub(one,step)
        assert v.lo > 0 or v.hi < 0, ("uncertain sign",t)
        magnitude = v if v.lo > 0 else g.sub(g.fraction(0),v)
        c = g.root(g.div(magnitude,u),3)
        square = g.mul(c,c)
        s = g.div(one,g.root(g.add(one,g.mul(square,square)),4))
        tangential = g.mul(step,g.mul(c,s))
        new_v = g.sub(g.mul(complement,v),tangential) if v.lo>0 else g.add(g.mul(complement,v),tangential)
        u = g.add(g.mul(complement,u),g.mul(step,g.sub(one,s)))
        v = new_v
        if adaptive:
            log = g.add(log,g.log_increment(t))
    assert u.lo>0 and (v.lo>0 or v.hi<0)
    mag = v if v.lo>0 else g.sub(g.fraction(0),v)
    n = g.add(two,g.div(g.fraction(2*steps),g.add(two,log))) if adaptive else g.fraction(steps+2)
    ru = g.root(u,2)
    b = g.mul(n,g.mul(u,ru))
    z = g.mul(mag,g.mul(g.mul(n,g.root(n,2)),ru))
    def enclose(name,x,low,high):
        a,c=Fraction(low),Fraction(high)
        assert a*g.scale < x.lo <= x.hi < c*g.scale, (name,low,high)
        return f"{low} < {name} < {high}"
    if adaptive:
        assert log.lo>6*g.scale
        bounds=[enclose("N",n,"123.4","123.6"),enclose("b",b,"0.4957","0.4959"),enclose("z",z,"0.9782","0.9784")]
    else:
        bounds=[enclose("b",b,"0.6055","0.6057"),enclose("z",z,"0.9951","0.9953")]
    print(("log-adaptive" if adaptive else "harmonic"),steps,"updates;",digits,"decimal places;",g.checked_root_endpoints,"integer root brackets;",", ".join(bounds))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are the certificate checks")
    check(False)
    check(True)
