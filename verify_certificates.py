"""Exact finite controls for universal quadratic lattices and criterion sets.

Run without optimization. All checks are deterministic and use the Python
standard library. No external data, project imports or file writes are needed.
"""

import sys

if __name__ == "__main__":
    sys.dont_write_bytecode = True

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt, prod

if not __debug__:
    sys.exit("Verification requires assertions. Run without -O.")


# Frozen input families. The output signatures are compared before any success output.
PERIOD_CASES = ((2, 1009), (3, 1009), (4, 521), (5, 421), (6, 541))
SLICES = (17, 41, 73, 97, 1009, 10009, 100049)
GAUSS_MODULI = (2, 3, 4, 5, 8)
EXPECTED = {
    "TRACE17": (1, (8, 5), 4, (0, 1), 2),
    "OLD": (31, 257, ((5, 28), (6, 32), (7, 24), (10, 37), (13, 26), (14, 36),
                     (17, 12), (21, 36), (22, 8), (23, 4), (29, 8), (31, 6))),
    "TERNARY": (459, 31386, 290, 870, 758),
    "COVER": (361, 181, 3, 2, 421),
    "GAUSS": ((2, 4, (272, 272, 192)), (3, 81, (7290, 6561, 6561)),
              (4, 4, (70144, 71680, 49152)), (5, 1, (391250, 391250, 391250)),
              (8, 4, (18022400, 18350080, 12582912))),
    "HENSEL": ((8, 2, 2, 16, 8), (16, 8, 8, 4096, 3584)),
    "BINARY": (15, ((11, 12), (19, 2), (29, 1)), 9331200000, 62640000000000, 37360000000000),
    "EXPONENTS": (76, 7524, ((5, 48, 208, 1504), (6, 56, 256, 1848))),
    "GRID": ((2, 12, 312, 26, 52), (3, 62, 2162, 253, 495), (4, 312, 14937, 2826, 6480)),
    "SLICES": ((17, 4, 2, 2), (41, 6, 2, 10), (73, 8, 2, 6), (97, 10, 2, 22),
               (1009, 32, 12, 246), (10009, 100, 32, 2490), (100049, 316, 142, 25010)),
    "PERIODS": ((2, 1009, 8, 8, 2, 246), (3, 1009, 27, 21, 15, 37271),
                (4, 521, 64, 16, 8, 530903), (5, 421, 125, 5, 5, 9819947),
                (6, 541, 216, 6, 6, 964514957)),
}


def det(matrix):
    """Fraction-free elimination, with pivoting and exact division checks."""
    a = [list(row) for row in matrix]
    n = len(a)
    assert all(len(row) == n for row in a)
    if not n:
        return 1
    sign = prev = 1
    for i in range(n - 1):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        pivot = a[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                a[j][k], rem = divmod(pivot * a[j][k] - a[j][i] * a[i][k], prev)
                assert rem == 0, "non-exact Bareiss division"
        prev = pivot
    return sign * a[-1][-1]


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def squarefree(n):
    assert n > 0
    return all(n % (p * p) for p in range(2, isqrt(n) + 1))


def column_solve(a, b):
    d = det(a)
    assert d
    z = []
    for j in range(len(b)):
        mat = [row[:] for row in a]
        for i in range(len(b)):
            mat[i][j] = b[i]
        q, r = divmod(det(mat), d)
        assert r == 0, "expected an integral quotient in the period order"
        z.append(q)
    return z


def check_trace_square(mutate):
    # O_17 with w^2=w+4. Pair (a,b) means a+bw. Delta=(2w-5)/sqrt(17).
    def mul(x, y):
        a, b = x
        c, d = y
        return (a * c + 4 * b * d, a * d + b * c + b * d)

    def norm(x):
        a, b = x
        return a * a + a * b - 4 * b * b

    root = (2, 1)
    target = mul(root, root)
    assert target == (8, 5) and norm(root) == 2
    z = (-5, 2) if not mutate else (-4, 2)
    # Witness stays totally positive after mutation. Signs at the two embeddings
    # of the numerator are opposite, in the same order as sqrt(17).
    assert z[1] > 0 and norm(z) < 0
    num = mul(z, target)
    assert num[1] == 1, f"trace-one witness failed: Tr(delta*a)={num[1]}, expected 1"
    assert num == (0, 1) and norm(target) == 17 // 4 == 4
    return (1, target, norm(target), num, norm(root))


def check_ternary():
    # Every k<=290 has a representation in Z[w]^3, w^2=w+1.
    # This controls the rank-three obstruction: two real coordinates are allowed.
    # Construct sums using exact multiplication instead of any field approximation.
    def mul(x, y):
        a, b = x
        c, d = y
        return (a * c + b * d, a * d + b * c + b * d)

    def add(x, y):
        return x[0] + y[0], x[1] + y[1]

    def gram(u, v):
        p = (0, 0)
        for x, y in zip(u, v):
            p = add(p, mul(x, y))
        return p

    def norm(x):
        a, b = x
        return a * a + a * b - b * b

    unary = {}
    for a in range(18):
        for b in range(-17, 18):
            z = (a, b)
            if a * a + b * b <= 290:
                unary[mul(z, z)] = z
    binary = {}
    for t, x in unary.items():
        for u, y in unary.items():
            if t[0] + u[0] <= 290:
                binary.setdefault(add(t, u), (x, y))
    vectors = []
    for k in range(1, 291):
        for (a, b), z in unary.items():
            y = binary.get((k - a, -b))
            if y is not None:
                v = (*y, z)
                assert gram(v, v) == (k, 0)
                vectors.append(v)
                break
        else:
            raise AssertionError(("missed ternary control", k))
    axes = [tuple((int(i == j), 0) for j in range(3)) for i in range(3)]
    assert [[gram(a, b) for b in axes] for a in axes] == [
        [(int(i == j), 0) for j in range(3)] for i in range(3)]
    mixed = [gram(a, v) for a in axes for v in vectors]
    assert any(y for x, y in mixed)
    # The axis pairings include irrational elements.
    assert all(norm(z) != 0 for z in mixed if z != (0, 0))
    assert any(gram(v, v) == (7, 0) for v in vectors)
    return (len(unary), len(binary), len(vectors), len(mixed), sum(bool(y) for x, y in mixed))


def trace_slices():
    # The trace-one slice at quadratic prime discriminant d is
    # gamma=(1+k/sqrt(d))/2, k odd. No rational prime divides gamma*D_K
    # as an ideal, so squarefree norm and squarefree ideal are equivalent.
    answer = []
    for d in SLICES:
        assert d % 4 == 1 and prime(d)
        nums = [(d - k * k) // 4 for k in range(-isqrt(d), isqrt(d) + 1) if k % 2]
        assert all(v > 0 for v in nums)
        sf = [v for v in nums if squarefree(v)]
        assert sf and max(sf) <= d // 4
        for p in (2, 3, 5, 7, 11, 13, 17):
            # Parameter k=2z+1, N=(d-1)/4-z(z+1).
            total = sum(((d - 1) // 4 - z * (z + 1)) % (p * p) == 0
                        for z in range(p * p))
            split = d % 8 == 1 if p == 2 else pow(d, (p - 1) // 2, p) == 1
            assert total == 2 * int(split), (p, d, total)
        answer.append((d, len(nums), len(sf), max(sf)))
    return tuple(answer)


def periods(e, p):
    """Construct the full ring by exact cyclotomic period arithmetic."""
    assert prime(p) and (p - 1) % (2 * e) == 0
    h = (p - 1) // e
    omega = next(w for w in range(2, p) if pow(w, e, p) == 1 and
                 all(pow(w, j, p) != 1 for j in range(1, e)))
    logs = {pow(omega, j, p): j for j in range(e)}
    typ = {x: logs[pow(x, h, p)] for x in range(1, p)}
    assert set(Counter(typ.values()).values()) == {h}
    assert typ[p - 1] == 0
    counts = Counter((typ[x], typ[1 - x + p]) for x in range(2, p))
    table = [[[counts[((i-k) % e, (j-k) % e)] - h * int(i == j)
              for k in range(e)] for j in range(e)] for i in range(e)]

    def mm(x):
        return [[sum(x[i] * table[i][j][k] for i in range(e))
                 for j in range(e)] for k in range(e)]

    def mul(x, y):
        return [sum(a * b for a, b in zip(row, y)) for row in mm(x)]

    unit = [-1] * e
    eye = [[int(i == j) for i in range(e)] for j in range(e)]
    assert mm(unit) == eye
    gram = [[-sum(v) for v in row] for row in table]
    assert gram == [[p * int(i == j) - h for i in range(e)] for j in range(e)]
    assert det(gram) == p ** (e - 1)
    for i, j, k in product(range(e), repeat=3):
        assert mul(table[i][j], eye[k]) == mul(eye[i], table[j][k])

    # pi = product_{x in H} (1-zeta^x). Convert the cyclic coefficients to periods.
    poly = [1] + [0] * (p - 1)
    for a in range(1, p):
        if typ[a] == 0:
            poly = [z - poly[(i - a) % p] for i, z in enumerate(poly)]
    pi = [poly[next(x for x in typ if typ[x] == j)] - poly[0] for j in range(e)]
    assert all(poly[x] - poly[0] == pi[typ[x]] for x in typ)
    mp = mm(pi)
    assert det(mp) == p and (-sum(pi)) % p == 0
    assert all(sum(row) % p == 0 for row in zip(*mp))
    # The central body has |gamma_i-1/e|<1/(3e), so ratios are <2.
    # With u=p gamma, sum u_i=-p in period coefficients; tr((gamma-1/e)^2)
    # equals sum((e*u_i+p)^2)/(e^2*p).
    r = isqrt((p - 1) // 9)
    choices = [j for j in range(-(p // e) - r - 2, -(p // e) + r + 2)
               if abs(e * j + p) <= r]
    values = []
    for prefix in product(choices, repeat=e - 1):
        u = [*prefix, -p - sum(prefix)]
        radius = sum((e * z + p) ** 2 for z in u)
        if 9 * radius >= p:
            continue
        a = column_solve(mp, u)
        assert mul(pi, a) == u and -sum(u) == p
        assert e * e * (-sum(mul(u, u))) == p * radius + e * p * p
        n = det(mm(a))
        assert 0 < n * e ** e <= p ** (e - 1) and p * n == det(mm(u))
        values.append(n)
    sf = [v for v in values if squarefree(v)]
    assert sf, ("no squarefree witness", e, p)
    return (e, p, e ** 3, len(values), len(sf), max(sf))


def old_list():
    # Exhaust all integral pairings with the bases that the tests force.
    # A represented value can be dependent on an existing basis only if its
    # integral pairing column b satisfies b^t adj(B) b = 2k det(B).
    def column_entries(matrix, k):
        ranges = [range(-isqrt(2 * k * row[i]), isqrt(2 * k * row[i]) + 1)
                  for i, row in enumerate(matrix)]
        for u in product(*ranges):
            yield [row + [x] for row, x in zip(matrix, u)] + [list(u) + [2 * k]]

    def can_fit3(a, k):
        # Complete the square in the last pairing. Necessary and sufficient in
        # the rational span with integral pairings, no claimed lattice membership.
        x, y, z = a[0]
        _, w, t = a[1]
        _, _, v = a[2]
        A, B, C = w * v - t * t, z * t - y * v, y * t - z * w
        E, F, G = x * v - z * z, y * z - x * t, x * w - y * y
        assert G > 0
        d = det(a)
        for i in range(0, isqrt(2 * k * x) + 1):
            for j in range(-isqrt(2 * k * w), isqrt(2 * k * w) + 1):
                u = C * i + F * j
                h = A * i * i + 2 * B * i * j + E * j * j - 2 * k * d
                delta = u * u - G * h
                if delta < 0:
                    continue
                r = isqrt(delta)
                if r * r == delta:
                    for m in {r, -r}:
                        if (m - u) % G == 0:
                            b = (i, j, (m - u) // G)
                            ext = [row + [n] for row, n in zip(a, b)] + [list(b) + [2 * k]]
                            assert det(ext) == 0
                            return True
        return False

    forced = Counter()
    current = [[[2]]]
    for k in range(2, 291):
        nxt = []
        for a in current:
            if len(a) == 3:
                if can_fit3(a, k):
                    nxt.append(a)
                else:
                    forced[k] += 1
                continue
            options = [(det(b), b) for b in column_entries(a, k)]
            if any(d == 0 for d, b in options):
                nxt.append(a)
            else:
                nxt.extend(b for d, b in options if d > 0)
        current = nxt
        if not current:
            break
    assert not current and forced, "surviving ternary pairing pattern"
    return (k, sum(forced.values()), tuple(sorted(forced.items())))


def check_cover():
    # F=Q(sqrt 2), O^vee=(2 sqrt 2)^(-1) O. Test all x modulo O^vee on (1/q)O^vee.
    # a=64 u^2, u=3+2 sqrt(2); write b=u b', c=c'/u. Then x'=x u^2.
    # Work with numerator coordinates of x' in the trace-dual basis.
    q = 19
    assert 64 ** 2 > 4 ** 2 * 8 ** 2
    assert 3 * 3 - 2 * 2 * 2 == 1

    def mult(x, y):
        a, b = x
        c, d = y
        return a * c + 2 * b * d, a * d + b * c

    def centered(z):
        return (z + q // 2) % q - q // 2

    # |r| + |s|sqrt(2) <=16 on the first two coordinates.
    candidates = [(a, b) for a in range(17) for b in range(-11, 12)
                  if (a or b > 0) and (16 - a) ** 2 >= 2 * b ** 2]
    candidates.sort(key=lambda v: (v[0] ** 2 + 2 * v[1] ** 2, v))
    norms, depths = [], []
    for i, j in product(range(q), repeat=2):
        x = mult((i, j), (17, 12))
        for step, b in enumerate(candidates, 1):
            r, s = map(centered, mult(x, b))
            # |(r+s sqrt2)/(2q sqrt2)|<=1/4 at both embeddings.
            if q - 2 * abs(s) >= 0 and 2 * r * r <= (q - 2 * abs(s)) ** 2:
                depths.append(step)
                n = abs(b[0] ** 2 - 2 * b[1] ** 2)
                assert 1 <= n <= 256
                norms.append(n)
                break
        else:
            raise AssertionError(("uncovered dual frequency", i, j))
    return (len(depths), len(candidates), max(depths), max(norms), sum(norms))


def check_gauss(f):
    # Ring Z[sqrt(2)] / f. Primitive additive character on the second coefficient.
    # Q=N(x,y)+N(z,t)+u^2 with N(x,y)=x^2+xy+y^2. N(det B)=18^2.
    p = next(p for p in (2, 3, 5) if f % p == 0)
    R = tuple(product(range(f), repeat=2))
    size = len(R)
    zero = (0, 0)
    one = (1, 0)

    def add(*xs):
        return sum(x[0] for x in xs) % f, sum(x[1] for x in xs) % f

    def mul(x, y):
        a, b = x
        c, d = y
        return (a * c + 2 * b * d) % f, (a * d + b * c) % f

    def conv(a, b):
        c = Counter()
        for x, r in a.items():
            for y, s in b.items():
                c[add(x, y)] += r * s
        return c

    def pair(x, y):
        return add(mul(x, x), mul(x, y), mul(y, y))

    H = [(x, y) for x, y in product(R, repeat=2)
         if add(x, x, y) == add(y, y, x) == zero]
    T = [x for x in R if add(x, x) == zero]
    ker = len(H) ** 2 * len(T)
    assert ker <= 18 ** 2
    base = Counter(pair(x, y) for x, y in product(R, repeat=2))
    coeffs = []
    for a, b in ((zero, zero), (one, (0, 1)), ((0, 1), one)):
        left = Counter(add(pair(x, y), mul(a, x)) for x, y in product(R, repeat=2))
        tail = Counter(add(mul(x, x), mul(b, x)) for x in R)
        dist = conv(conv(left, base), tail)
        assert sum(dist.values()) == size ** 5
        coeffs.append(dist[one])
        hist = Counter()
        for t, count in dist.items():
            hist[t[1]] += count
        # Equality in Z[zeta_f] after differencing. For f=p^j the coefficients
        # of a zero sum are constant on every class modulo f/p.
        A = [sum(hist[x] * hist[(x - u) % f] for x in range(f)) for u in range(f)]
        ker_hist = Counter()
        for (x, y), (z, t), v in product(H, H, T):
            u = add(pair(x, y), pair(z, t), mul(v, v), mul(a, x), mul(b, v))
            ker_hist[u[1]] += 1
        rem = [A[i] - size ** 5 * ker_hist[i] for i in range(f)]
        assert all(rem[i] == rem[(i + f // p) % f] for i in range(f))
    assert coeffs[0] > 0
    if f == 5:
        assert ker == 1
    return (f, ker, tuple(coeffs))


def check_hensel():
    # For pi=sqrt(2), d=v_pi(2)=2. Perturb four coordinates modulo pi^5
    # at (1,0,0,0,1), Q=2. Keep solving in the last coordinate, of derivative 2.
    totals = []
    for f in (8, 16):
        def mul(x, y):
            a, b = x
            c, d = y
            return (a * c + 2 * b * d) % f, (a * d + b * c) % f

        def pair(x, y):
            terms = (mul(x, x), mul(x, y), mul(y, y))
            return tuple(sum(a) % f for a in zip(*terms))

        ideal = tuple(product(range(0, f, 8), range(0, f, 4)))
        squares = {mul(v, v) for v in product(range(1, f, 4), range(0, f, 2))}
        count = 0
        needed = Counter()
        for x, y, z, t in product(ideal, repeat=4):
            a, b = pair((x[0] + 1, x[1]), y)
            c, d = pair(z, t)
            target = ((2 - a - c) % f, (-b - d) % f)
            assert target in squares
            needed[target] += 1
            count += 1
        assert set(needed) == squares and len(needed) > 1
        totals.append((f, len(ideal), len(squares), count, count - needed[(1, 0)]))
    return tuple(totals)


def check_grid():
    # Closed boxes, so contacts on a boundary also count. Group by the exact
    # affine level. Check every possible integer level for every listed normal.
    answer = []
    for s in ((7, 13), (8, 9, 11), (8, 9, 10, 12)):
        n = len(s)
        cap = (n + 2) * prod(s[1:])
        assert cap < prod(s)
        tested = worst = normals = 0
        for a in product(range(-2, 3), repeat=n):
            if not any(a) or next(x for x in a if x) < 0:
                continue
            normals += 1
            # Histogram of the minimum on each box by exact convolution.
            counts = Counter({0: 1})
            for u, length in zip(a, s):
                new = Counter()
                for j in range(length):
                    for b, c in counts.items():
                        new[b + j * u + min(0, u)] += c
                counts = new
            width = sum(abs(x) for x in a)
            assert sum(counts.values()) == prod(s)
            for level in range(min(counts), max(counts) + width + 1):
                occupied = sum(counts[level - j] for j in range(width + 1))
                assert occupied <= cap, (a, level, occupied, cap)
                worst = max(worst, occupied)
                tested += 1
        answer.append((n, normals, tested, worst, cap))
    return tuple(answer)


def check_relative_rank():
    # b=i+jw, w=(1+sqrt(5))/2. List entries up to sign.
    table = {
        (0, 0): (29, 6), (1, 0): (19, 5), (2, 0): (11, 4),
        (0, 1): (11, 4), (1, -1): (11, 8), (1, 1): (11, 4),
        (2, -1): (11, 4), (-1, 2): (11, 4),
    }
    all_pairs = set()
    for j in range(-2, 3):
        for i in range(-3, 4):
            u = 2 * i + j
            rem = 32 - u * u - 5 * j * j
            if rem > 0 and rem * rem > 20 * u * u * j * j:
                all_pairs.add((i, j))
    assert all_pairs == set(table) | {(-i, -j) for i, j in table}
    counts = Counter()
    for i, j in sorted(all_pairs):
        p, r = table[(i, j)] if (i, j) in table else table[(-i, -j)]
        assert prime(p) and p != 5 and (r * r - r - 1) % p == 0
        b = (i + j * r) % p
        assert pow((b * b - 8) % p, (p - 1) // 2, p) == p - 1
        solutions = sum((x * x + b * x * y + 2 * y * y) % p == 0
                        for x, y in product(range(p), repeat=2))
        assert solutions == 1, ("binary form has a projective zero", i, j, p)
        counts[p] += 1
    h = 10 ** 28
    assert 10 ** 116 > (10 * h * h) ** 2
    assert 350 ** 2 * 520 ** 2 < h and 260 ** 2 < h
    assert (116 ** 2) * 5 <= 260 ** 2 and 116 ** 2 * 20 <= 520 ** 2
    assert 58 * (h + 16) <= 60 * h
    assert 8 * ((h + 16) ** 2 - h ** 2) < 512 * h and 8 * 512 < h
    inv = 2 * 60 ** 2 * 6 * 60 ** 3
    growth = 3 * 10 ** 10 * 9 * 232
    assert inv < 10 ** 10 and growth ** 2 < h
    return (len(all_pairs), tuple(sorted(counts.items())), inv, growth, isqrt(h) - growth)


def check_exponents():
    # Independent accounting in eighths of powers of D and V.
    records = []
    for m in range(5, 81):
        assert 2 * m - 5 >= 5  # zeta exponent in quarters
        # The nonzero-frequency bound includes sqrt(V), (D sqrt(V))^(m+1/4).
        d8, v8 = 8 * m + 2, 4 * m + 1 + 4
        assert max(d8, v8) <= 8 * (m + 1)
        for s in range(1, 100):
            assert 2 * (2 * s) + 1 <= 5 * s
        if m in (5, 6):
            a, b = 8 * (m + 1), 8 * (m + 1 + 5 * (m - 1))
            records.append((m, a, b, a + 7 * b))
    return (76, 76 * 99, tuple(records))


def exponents(mutate):
    # Enumerate all subsets of the new coordinates, both endpoints of the
    # saturation interval, and the actual positive-part breakpoints.
    results = []
    count = 0
    for proof in ["all", "plain", "four"]:
        moment = proof != "plain"
        p = {"all": Q(21, 5), "plain": Q(5), "four": Q(4)}[proof]
        if proof == "all" and mutate:
            p -= Q(1, 100)
        for r, b in [(4, 0), (4, 1), (3, 0), (3, 1)]:
            if proof == "four" and r != 4:
                continue
            s = (4 if r == 4 else 6) + b
            m = r+s
            sigma = Q(m-4, 2)
            power = Q(r, 4 if moment else 2)
            worst = None
            for a in ([Q(0), Q(1, 4), Q(1, 2)] if r == 4 else [Q(0)]):
                u = [Q(1, 4)-a/2]*(s-b) + [Q(1, 2)-a/2]*b
                for t in sorted({Q(0), Q(1), *u, 1+max(u)}):
                    gain = [(Q(0), Q(0))]
                    if moment:
                        gain += [(power/2, power*(1-t/2-(p-a)/4)),
                                 (power, power*(Q(3, 2)-t-(p-a)/2))]
                    for delta, add in gain:
                        for mask in product([False, True], repeat=s):
                            k = sum(mask)
                            h = max(0, 1-2*(1-delta)/k)*sum(u) if k else 0
                            if proof == "four" and b and k == 1 and not mask[-1]:
                                h = min(h, sum(u[:-1]))
                            left = sigma*(t-(p-a)/2)+power*max(0, 1-t)+add+h
                            for j in range(s):
                                if not mask[j]:
                                    left += max(Q(1, 2)+u[j]-t, (1+u[j]-t)/2)
                            assert left <= 0, ("conductor budget exceeded", p, r, b, a, t, mask, left)
                            count += 1
                            worst = left if worst is None else max(left, worst)
            results.append(str(worst))
    v = tuple(8*(m+1+7*(m+1+5*(m-1))) for m in (5, 6))
    return count, tuple(results), v


def ramified():
    # The DVR Z_2[pi], pi^3 = 2. Work mod pi^9 and pi^10.
    # Q = xy + z^2 + binary terms. At x=y=0,z=1, derivative in z has valuation 3.
    out = []
    for n in (9, 10):
        mod = tuple(2**((n+2-i)//3) for i in range(3))
        def ideal(k):
            return list(product(*(range(0, mod[i], 2**max(0, (k+2-i)//3)) for i in range(3))))
        def add(*terms):
            return tuple(sum(x[i] for x in terms) % mod[i] for i in range(3))
        def mul(a, b):
            c = [0]*3
            for i, j in product(range(3), repeat=2):
                c[(i+j) % 3] += a[i]*b[j]*2**((i+j)//3)
            return tuple(c[i] % mod[i] for i in range(3))
        one = (1, 0, 0)
        assert len(ideal(0)) == 2**n
        pi = (0, 1, 0)
        assert mul(pi, mul(pi, pi)) == (2, 0, 0)
        roots = Counter(mul(add(one, u), add(one, u)) for u in ideal(4))
        assert len(roots) == 2**(n-7)
        assert all(c == 8 for c in roots.values())
        # For the single-coordinate Hensel test it suffices to exhaust all errors in pi^7.
        assert set(roots) == {add(one, a) for a in ideal(7)}
        # Independent kernel test for the integral cross term pi^2 xy and z^2.
        v = mul(pi, pi)
        ker = [x for x in ideal(0) if mul(x, v) == (0, 0, 0)]
        ker2 = [x for x in ideal(0) if add(x, x) == (0, 0, 0)]
        assert len(ker)**2 * len(ker2) == 2**7
        out.append((n, len(roots), sum(roots.values()), len(ker)**2*len(ker2)))
    return tuple(out)


def finite_fourth():
    # Exact cyclic group ring. The sum over all inverse parameters mod n
    # of |sum_x m_x e(t x^2/n)|^4 extracts the equal-sums-of-two-squares count.
    results = []
    for n in (9, 25, 35, 49):
        hist = Counter((x*x) % n for x in range(-11, 14))
        pairs = Counter()
        for u, v in product(hist, repeat=2):
            pairs[(u+v) % n] += hist[u]*hist[v]
        diffs = Counter()
        for u, v in product(hist, repeat=2):
            diffs[(u-v) % n] += hist[u]*hist[v]
        sums = Counter()
        for x, y in product(diffs, repeat=2):
            sums[(x+y) % n] += diffs[x]*diffs[y]
        expected = sum(i*i for i in pairs.values())
        assert sums[0] == expected
        primitive = Counter()
        for b in range(n):
            if gcd(n, b) == 1:
                for val, mul in sums.items():
                    primitive[(val*pow(b, -1, n)) % n] += mul
        # Ramanujan sum c_n(x) from inclusion-exclusion on gcd(t,n).
        def mu(h):
            ans = 1
            for p in range(2, h+1):
                if h % p == 0:
                    h //= p
                    if h % p == 0:
                        return 0
                    ans = -ans
            return ans
        def ram(x):
            return sum(d*mu(n//d) for d in range(1, n+1) if gcd(x, n) % d == 0)
        energy = sum(val*ram(k) for k, val in sums.items())
        phi = sum(gcd(i, n) == 1 for i in range(n))
        assert phi*energy == sum(v*ram(k) for k, v in primitive.items())
        assert 0 < energy <= n*expected
        results.append((n, expected, energy))
    return tuple(results)


def triangular():
    # For two local coordinates verify annihilators, index factorization and the
    # possibility of a translated support. Includes non-diagonal integral Grams.
    cases = large = 0
    for n in (2, 3, 4, 5, 8, 9):
        points = list(product(range(n), repeat=2))
        for a, b, c in product((1, 2, 3), (0, 1, 2, 3), (1, 2, 4)):
            if 4*a*c <= b**2:
                continue
            image = {((2*a*x+b*y) % n, (b*x+2*c*y) % n) for x, y in points}
            rad = [(x, y) for x, y in points if (2*a*x+b*y) % n == (b*x+2*c*y) % n == 0]
            ann = {(u, v) for u, v in points if all((x*u+y*v) % n == 0 for x, y in rad)}
            assert ann == image
            h1 = n//len({x for x, y in image})
            h2 = n//sum(x == 0 for x, y in image)
            assert h1*h2 == len(rad) and (4*a*c-b*b) % len(rad) == 0
            possible = {(u, v) for u, v in points
                        if all((a*x*x+b*x*y+c*y*y+x*u+y*v) % n == 0 for x, y in rad)}
            u, v = next(iter(possible))
            assert possible == {((x+u) % n, (y+v) % n) for x, y in image}
            large += int((0, 0) not in possible)
            cases += 1
    assert large
    return cases, large


def relative():
    # Exhaust the fundamental coefficients using 2b=u+v*sqrt(5).
    # Search all degree-one residues, independently of the table above.
    data = []
    for i, j in product(range(-5, 6), repeat=2):
        x = abs(2*i+j)
        s = 32-x*x-5*j*j
        if s <= 0 or s*s <= 20*j*j*x*x:
            continue
        valid = []
        for p in (11, 19, 29):
            for t in range(p):
                if (t*t-t-1) % p == 0:
                    # Anisotropic iff x^2+(i+j*t)x+2 has no root.
                    if all((z*z+(i+j*t)*z+2) % p for z in range(p)):
                        valid.append(p)
        assert valid
        data.append((i, j, min(valid)))
    assert len(data) == 15
    # Verify the exact choices of lifts used in the appendix.
    assert prime(311) and (59*59-59-1) % 311 == (253*253-253-1) % 311 == 0
    for i, j, _ in data:
        w = 253 if i == 0 and abs(j) == 1 else 59
        assert (w*w-w-1) % 311 == 0
        assert pow(((i+j*w)**2-8) % 311, 155, 311) == 310
    assert pow((59**2-8) % 311, 155, 311) == 1
    # Recover a stronger single-prime certificate, if one exists.
    good = []
    for p in range(3, 501, 2):
        if p == 5 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        roots = [w for w in range(p) if (w*w-w-1) % p == 0]
        if all(any(pow(((a+b*w)**2-8) % p, (p-1)//2, p) == p-1 for w in roots) for a, b, _ in data):
            good.append(p)
    inverse = 12*60**5
    assert inverse < 10**10 and 27*232*10**10 < 10**14
    for bound, height in ((29, 10**16), (311, 10**20)):
        field_bound = 10**(66 if bound == 29 else 82)
        assert (10*height**2)**2 <= field_bound
        det_scale = 16*bound
        assert (18*18*det_scale**2)**2 < height
        assert (216*bound**2)**2 < height
        assert (4*bound)**2 < height and (9*bound)**2 < height
        assert 24*10**6 < height
        assert (height+16)**2*2 < 3*height**2
    return len(data), tuple(sorted(Counter(t for _, _, t in data).items())), tuple(good)


def simplex():
    # Multiplicity of exclusive vectors from classes in other fibres.
    for f in range(2, 81):
        count = 3**(f-1)
        assert min(3*2**(f-1), count+3) == 3*2**(f-1)
        assert 2*count > count+2
    checks = 0
    for d in range(1, 10):
        # A simplex vector space is coordinates on d+1 vertices modulo constants.
        # Rays are the coordinate functions. For each pair the other d-1 rays
        # span the equal-value hyperplane. Check the rank by a finite field.
        rays = [[int(i == j)-int(i == d) for j in range(d)] for i in range(d+1)]
        for a, b in combinations(range(d+1), 2):
            coords = [0 if j in {a, b} else 1 for j in range(d+1)]
            mat = [row[:] for j, row in enumerate(rays) if coords[j]]
            for j in range(d):
                pivot = next((row for row in mat if row[j] % 101), None)
                if pivot is not None:
                    mat.remove(pivot)
                    for row in mat:
                        c = row[j]*pow(pivot[j], -1, 101) % 101
                        for l in range(d):
                            row[l] = (row[l]-c*pivot[l]) % 101
            assert not mat
            checks += 1
    return checks, 79


def squares():
    # Separate ideal-squarefree and ordinary integer-squarefree tests.
    # Use Q(zeta_7)^+ with r^3+r^2-2r-1=0. The polynomial has discriminant 49.
    # Produce a principal squarefree ideal of nonsquarefree absolute norm:
    # (2) is prime in this cubic field.
    assert all((x**3+x**2-2*x-1) % 2 for x in (0, 1))
    out = []
    for d in (229, 997, 2017, 4001, 65537):
        assert d % 4 == 1 and all(d % j for j in range(2, isqrt(d)+1))
        # gamma = (1+k/sqrt(d))/2, Tr = 1. Detect local p^2 failures by
        # lifting the polynomial z^2+z-(d-1)/4 at its simple roots.
        zvals = [z for z in range(-isqrt(d), isqrt(d)+1) if (2*z+1)**2 < d]
        cutoff = isqrt(d//4)
        remaining = set(zvals)
        for p in range(2, cutoff+1):
            if any(p % j == 0 for j in range(2, isqrt(p)+1)):
                continue
            for x in range(p):
                a = x*x+x-(d-1)//4
                if a % p:
                    continue
                root = x+p*((-a//p)*pow(2*x+1, -1, p) % p)
                remaining -= {z for z in zvals if (z-root) % (p*p) == 0}
        data = [(d-(2*z+1)**2)//4 for z in remaining]
        assert data and max(data) <= d//4
        out.append((d, len(remaining), max(data)))
    return tuple(out)


ADDITIONAL = {
    "EXP": (7840, ('-1/5', '-1/10', '0', '-1/20', '0', '-1/4', '-1/4', '-1/2', '0', '0'), (1504, 1848)),
    "DYADIC": ((9, 4, 32, 128), (10, 8, 64, 128)),
    "FOURTH": ((9, 56769, 26118), (25, 18625, 12500), (35, 15623, 38412), (49, 10431, 65226)),
    "KERNEL": (192, 22),
    "RELATIVE": (15, ((11, 12), (19, 2), (29, 1)), (311, 479)),
    "FACES": (165, 79),
    "SIEVE": ((229, 12, 57), (997, 24, 249), (2017, 14, 502), (4001, 30, 998), (65537, 124, 16382)),
}


def main():
    args = sys.argv[1:]
    if args not in ([], ["--mutate"]):
        print("usage: python -B verify_certificates.py [--mutate]", file=sys.stderr)
        return 2
    if args:
        # Exercise each corrupted input separately so neither masks the other.
        failures = []
        for name, test in (("TRACE17", check_trace_square), ("EXP", exponents)):
            try:
                test(True)
            except AssertionError as error:
                failures.append((name, str(error)))
        assert len(failures) == 2, "a corrupted certificate was accepted"
        assert "Tr(delta*a)=6" in failures[0][1]
        assert "Fraction(1, 80)" in failures[1][1]
        for name, error in failures:
            print(name, error, file=sys.stderr)
        return 1
    results = {
        "TRACE17": check_trace_square(False),
        "OLD": old_list(),
        "TERNARY": check_ternary(),
        "COVER": check_cover(),
        "GAUSS": tuple(check_gauss(f) for f in GAUSS_MODULI),
        "HENSEL": check_hensel(),
        "BINARY": check_relative_rank(),
        "EXPONENTS": check_exponents(),
        "GRID": check_grid(),
        "SLICES": trace_slices(),
        "PERIODS": tuple(periods(e, p) for e, p in PERIOD_CASES),
        "EXP": exponents(False),
        "DYADIC": ramified(),
        "FOURTH": finite_fourth(),
        "KERNEL": triangular(),
        "RELATIVE": relative(),
        "FACES": simplex(),
        "SIEVE": squares(),
    }
    expected = {**EXPECTED, **ADDITIONAL}
    assert len(expected) == 18 and tuple(results) == tuple(expected)
    for name, signature in expected.items():
        assert results[name] == signature, (name, results[name], signature)
    for name, value in results.items():
        print(name, value)
    print("PASS", len(results), "exact case groups")
    return 0


if __name__ == "__main__":
    sys.exit(main())
