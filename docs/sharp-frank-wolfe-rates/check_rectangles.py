#!/usr/bin/env python3
"""Exact tail inequalities for the two canonical quartic-ball open-loop runs.

All literals enter as rationals. Fractional powers use integer inequalities
on a 10^-24 grid; displayed numerical bounds are not inputs to any test
unless they are precisely the rational margins appearing in the proof.
Run with Python 3 and its standard library.
"""
from dataclasses import dataclass
from fractions import Fraction as F

GRID = 10**24


def root_bounds(x, degree):
    """Return certified rational endpoints for the positive real root."""
    assert x >= 0 and degree >= 1
    numerator = x.numerator * GRID**degree
    denominator = x.denominator
    low, high = 0, 1
    while high**degree * denominator <= numerator:
        high *= 2
    while high > low + 1:
        middle = (low + high) // 2
        if middle**degree * denominator <= numerator:
            low = middle
        else:
            high = middle
    assert low**degree * denominator <= numerator < high**degree * denominator
    return F(low, GRID), F(high, GRID)


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, other):
        other = box(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        other = box(other)
        all_products = [a * b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(all_products), max(all_products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        assert other.lo > 0
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return box(other) / self

    def power(self, exponent):
        """Monotone positive powers on nonnegative intervals."""
        e = F(exponent)
        assert e > 0 and self.lo >= 0
        if e.denominator == 1:
            return Interval(self.lo**e.numerator, self.hi**e.numerator)
        l, _ = root_bounds(self.lo**e.numerator, e.denominator)
        _, h = root_bounds(self.hi**e.numerator, e.denominator)
        return Interval(l, h)


def box(x, hi=None):
    if isinstance(x, Interval):
        assert hi is None
        return x
    return Interval(F(x), F(x if hi is None else hi))


count = 0


def check(name, condition):
    global count
    if not condition:
        raise AssertionError(name)
    print("PASS", name)
    count += 1


def harmonic():
    z, b, h = box(".9", "1.1"), box(".5", ".75"), box(0, "1/1000")
    u = (b * h).power("2/3")
    I = z.power("4/3") / b.power(2)
    S = 1 / (1 + I * u).power("1/4")
    check("H: u<.009, I<4.84, S>.989", u.hi < F(".009") and I.hi < F("4.84") and S.lo > F(".989"))
    # 0 <= (1-S)/u <= I/4, continued at u=0.
    A = box(1 - I.hi / 4, 1)
    check("H: -.21<A<=1", A.lo > F("-.21") and A.hi <= 1)
    deriv = box("2/3") / z.power("2/3") - 1
    check("H: -.4<H'<0", deriv.lo > F("-.4") and deriv.hi < 0)
    err = 2 * z.power("1/3") * (1 - S) + 2 * z * h
    check("H: bracket error <.026", err.hi < F(".026"))
    pref = (1 - 2 * A * h).power("1/2") * (1 + h).power("3/2")
    check("H: .998<prefactor<1.004", pref.lo > F(".998") and pref.hi < F("1.004"))
    znext = box(".998", "1.004") * (1 + box("-.04", ".04") + box("-.026", ".026"))
    check("H: strictly invariant transverse interval", znext.lo > z.lo and znext.hi < z.hi)
    check("H: edge bounds for z^(4/3)", z.power("4/3").lo > F(".85") and z.power("4/3").hi < F("1.16"))
    tau_min = F(".85") / F(".52")**2 / 4 - F(5, 32) * F("4.84")**2 * F(".009")
    check("H: A<.25 on lower band", tau_min > F(".75"))
    # (1+h)(1-.75h)-1 = h(.25-.75h) has strict positive scaled sign.
    check("H: lower radial sign after Bernoulli", F(".25") - F(".75") * h.hi > 0)
    A_min = 1 - F("1.16") / (4 * F(".70")**2)
    check("H: A>.4 and 1-3A<0 on upper band", A_min > F(".4") and 1 - 3*A_min < 0)
    step = b * ((1 + h) * (1 - 2 * A * h).power("3/2") - 1)
    check("H: |radial step|<.004", -F(".004") < step.lo and step.hi < F(".004"))
    check("H: step fits edge-band widths",
          F(".004") < min(F(".52") - b.lo, b.hi - F(".70"), b.hi - F(".52"), F(".70") - b.lo))


def log_rule():
    z, b = box(".82", "1.16"), box(".40", ".67")
    h, D = box(0, "1/120"), box(0, "1/4")
    # Rewrite Iu before interval evaluation to preserve the shared b dependency.
    Iu = (z / b).power("4/3") * h.power("2/3")
    I = z.power("4/3") / b.power(2)
    S = 1 / (1 + Iu).power("1/4")
    check("L: Iu<.172, I<8, S>.957", Iu.hi < F(".172") and I.hi < 8 and S.lo > F(".957"))
    check("L: |A|<=1", 1 - I.hi / 4 >= -1)
    A = box(-1, 1)
    deriv = box("2/3") / z.power("2/3") - 1
    check("L: -.4<H'<0", deriv.lo > F("-.4") and deriv.hi < 0)
    def H(x):
        return 2 * box(x).power("1/3") - x
    check("L: .936<H<1.072", H(z.hi).lo > F(".936") and H(z.lo).hi < F("1.072"))
    bracket = box(".936", "1.072") - 2 * z.power("1/3") * box(0, ".043") + 2 * h * z
    check("L: positive flip bracket", bracket.lo > 0)
    pref = (1 - 2 * A * h).power("1/2") * (1 + D * h).power("3/2")
    znext = bracket * pref
    check("L: .837<next z<1.105", znext.lo > F(".837") and znext.hi < F("1.105"))
    lower_u = (box(".42") * h).power("2/3")
    lower_I = z.power("4/3") / box(".42").power(2)
    check("L: I>4.3 and u<.024 on lower band", lower_I.lo > F("4.3") and lower_u.hi < F(".024"))
    tau_min = F("4.3") / 4 - F(5, 32) * F("4.3")**2 * F(".024")
    check("L: A<0 using monotonic quotient and Taylor lower bound", tau_min > 1)
    check("L: z^(4/3)<1.22", z.power("4/3").hi < F("1.22"))
    A_min = 1 - F("1.22") / (4 * F(".64")**2)
    check("L: A>.25 and D-3A<0 on upper band", A_min > F(".25") and D.hi - 3*A_min < 0)
    step = b * ((1 + D*h) * (1 - 2*A*h).power("3/2") - 1)
    check("L: |radial step|<.019", -F(".019") < step.lo and step.hi < F(".019"))
    check("L: step fits edge-band widths",
          F(".019") < min(F(".42") - b.lo, b.hi - F(".64"), b.hi - F(".42"), F(".64") - b.lo))


if __name__ == "__main__":
    harmonic()
    log_rule()
    print(f"{count} rational interval checks passed")
