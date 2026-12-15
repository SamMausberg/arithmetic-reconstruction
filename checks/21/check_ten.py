"""Polynomial identities for the two quartets in order ten.

The compactness argument and passage to a limit are in the paper.
SymPy checks the independent representatives, the corrections, the
real determinant tests and the two quadratic forms used at the limit.
"""
from sympy import I, Matrix, Rational, expand, factor, hessian, im, re, symbols

s, t, v, q, r, z, delta = symbols('s t v q r z delta', real=True)
p = 2*q+r+z
u, w = p+I*q, r+I*z
c, m = (-2+I)*u-(1+I)*w, 5*u+3*I*w
L = 5*q+3*r


def check_zero(expr):
    assert expand(expr) == 0, factor(expr)


def pairing(x, y):
    """Restriction of the form (s,t,s,v) to the two complex coordinates."""
    return expand(s*(re(x)+re(y))+t*im(x)+v*im(y))


def main():
    # Independent representatives on either side. The two remaining
    # representatives project to 1 and i on the last complex line.
    representatives = Matrix([[1, 0, 0, 0], [0, 0, 1, 0],
                              [0, 1, 0, 1], [0, 1, -1, 0]])
    assert abs(representatives.det()) == 1

    check_zero(im(c))
    check_zero(re(c)+(L+z))
    check_zero(im(m)-L)
    for d in (0, delta):
        md = m-4*d*(m+w)
        target = (v-t)*(L-4*d*(L+z))-4*t*(L+z)
        check_zero(pairing(4*I*c-md, md)-target)

    E1, E2, E3 = pairing(u, u), pairing(w, I*w), pairing(u+w, 0)
    E = Matrix([E1, E2, E3])
    d1 = E.jacobian([q, r, z]).det().subs(t, 0)
    d2 = E.jacobian([s, t, v]).det().subs(r, -5*q/3)
    check_zero(d1-s*(4*s**2+3*s*v+v**2))
    check_zero(d2-q*(15*q**2+13*q*z+12*z**2)/9)
    print('Determinants:', factor(d1), 'and', factor(d2))

    P = 16*s**2+2*s*v+v**2+15*t**2-2*s*t
    Q = 8*s**2+6*s*v+2*v**2+3*t**2+t*v
    check_zero(Rational(1, 2)*((L*(v-5*t)-4*t*z)*Q+t*L*P)
               -(9*s*v-19*s*t+3*t**2-18*t*v+5*v**2)*E1
               -(10*s*v-14*s*t-3*t**2-12*t*v+3*v**2)*E2
               -(t-v)*(8*s-3*t+7*v)*E3)
    for name, form in [('P', P), ('Q', Q), ('16Q-P', 16*Q-P)]:
        matrix = hessian(form, [s, t, v])/2
        minors = [matrix[:j, :j].det() for j in range(1, 4)]
        assert min(minors) > 0
        print(name, 'leading minors:', minors)
    print('All real identities hold. K = 16 and delta = 1/16 suffice.')


if __name__ == '__main__':
    main()
