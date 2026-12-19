"""Finite checks with exact arithmetic. Requires only the Python standard library."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def simplex(A, b, c):
    """Max c.x with Ax <= b, x >= 0, b >= 0. Bland pivots from the slack basis."""
    m, n = len(A), len(c)
    assert min(b) >= 0
    table = [[Q(v) for v in row] + [Q(i == j) for j in range(m)] + [Q(rhs)]
             for i, (row, rhs) in enumerate(zip(A, b, strict=True))]
    obj = [-Q(v) for v in c] + [Q(0)]*(m+1)
    basis = list(range(n, n+m))
    pivots = 0
    while True:
        k = next((j for j, v in enumerate(obj[:-1]) if v < 0), None)
        if k is None:
            break
        _, _, r = min((row[-1]/row[k], basis[i], i)
                      for i, row in enumerate(table) if row[k] > 0)
        pivot = table[r][k]
        table[r] = [v/pivot for v in table[r]]
        for row in [*table, obj]:
            if row is not table[r] and row[k]:
                factor = row[k]
                row[:] = [v-factor*w for v, w in zip(row, table[r], strict=True)]
        basis[r] = k
        pivots += 1
    x = [Q(0)]*n
    for j, row in zip(basis, table, strict=True):
        if j < n:
            x[j] = row[-1]
    y = obj[n:n+m]
    assert min(x+y) >= 0
    assert all(dot(row, x) <= rhs for row, rhs in zip(A, b, strict=True))
    assert all(dot(col, y) >= v for col, v in zip(zip(*A), c, strict=True))
    assert dot(c, x) == dot(b, y) == obj[-1]
    return x, pivots


def matrix(n, t, h):
    def u(i, j):
        if i < 2 and j < 2:
            return ((2, 0), (3, -t))[i][j]
        if j < 2:
            return -2*h
        if i < 2:
            return h + (Q(1, 3) if i == 0 else 1)
        return h - (i != j)
    return [[Q(u(i, j)) for j in range(n)] for i in range(n)]


def solve(u, conditional, eps=Q(0)):
    """Substitute the residual probability at (C,D), a feasible Nash vertex."""
    actions = range(len(u))
    cells = list(product(actions, repeat=2))
    cells.remove((0, 1))
    cells.append((0, 1))
    scores = [u[i][j]+u[j][i] for i, j in cells]
    A, b = [[1]*(len(cells)-1)], [1]
    rows = []
    for side, rec, dev in product(range(2), actions if conditional else [None], actions):
        if rec == dev:
            continue
        row = [u[dev][a[1-side]] - u[a[side]][a[1-side]]
               if rec is None or a[side] == rec else Q(0) for a in cells]
        rows.append(row)
        A.append([v-row[-1] for v in row[:-1]])
        b.append(eps-row[-1])
    x, steps = simplex(A, b, [v-scores[-1] for v in scores[:-1]])
    x.append(1-sum(x))
    assert min(x) >= 0 and sum(x) == 1
    assert max(dot(row, x) for row in rows) <= eps
    return dot(scores, x), steps


def nash(u):
    """Remove strictly dominated moves and enumerate all best-response intersections."""
    n = len(u)
    active = [i for i in range(n) if not any(
        all(a < b for a, b in zip(u[i], row)) for row in u)]
    assert active == [0, 1]
    diff = [u[0][j]-u[1][j] for j in active]
    assert diff[0] < 0 < diff[1]
    points = [Q(0), Q(1), diff[1]/(diff[1]-diff[0])]

    def utility(p, q):
        vals = [dot(row[:2], (q, 1-q)) for row in u]
        v = dot((p, 1-p), vals[:2])
        return v if v == max(vals) else None

    outcomes = []
    for p, q in product(points, repeat=2):
        r, s = utility(p, q), utility(q, p)
        if r is not None and s is not None:
            outcomes.append(r+s)
    assert len(outcomes) == 3
    return max(outcomes)


def zero_sum():
    # Shift the matrix to strict positivity. Maximize sum(x) with Mx <= 1.
    games = [[[-1, 1], [1, -1]], [[2, 0], [-1, 3]],
             [[0, 1, -1], [-1, 0, 1], [1, -1, 0]], [[2, 2, 1], [4, -1, 0]]]
    def upper(m):
        shift = 1-min(map(min, m))
        x, _ = simplex([[a+shift for a in row] for row in m], [1]*len(m), [1]*len(m[0]))
        z = sum(x)
        return 1/z-shift, [a/z for a in x]
    for m in games:
        v, q = upper(m)
        w, p = upper([[-a for a in col] for col in zip(*m)])
        assert v == -w == max(dot(row, q) for row in m) == min(dot(p, col) for col in zip(*m))
    return len(games)


def main():
    ts = list(map(Q, ['1/20', '1/2', '1', '5/3', '2', '3']))
    hs = list(map(Q, ['1', '7/4', '2', '201/100', '3', '12']))
    tolerances = list(map(Q, ['0', '1/7', '1/2', '1']))
    cases = programs = pivots = 0
    for n, t, h in product([2, 3, 4, 5, 7], ts, hs):
        if n == 2 and h != 1:
            continue
        u = matrix(n, t, h)
        assert nash(u) == 3
        ce, steps = solve(u, True)
        assert ce == 3+t/(t+2)
        cases += 1
        programs += 1
        pivots += steps
        for eps in tolerances:
            coarse, steps = solve(u, False, eps)
            g = 1 if n == 2 else max(1, 2*h-3)
            assert coarse == 3+g*(t+2*eps)/(t+2)
            if not eps:
                assert coarse-ce == (g-1)*t/(t+2)
            programs += 1
            pivots += steps
    print(f"Zero-sum saddle and dual checks: {zero_sum()} matrices")
    print(f"Chicken games: {cases}, three Nash profiles each, best welfare 3")
    print(f"CE programs: {cases}; coarse programs: {programs-cases} (including tolerance zero)")
    print(f"Exact LP primal/dual certificates: {programs}; pivots: {pivots}")
    print("n = 2,3,4,5,7; t = 1/20,1/2,1,5/3,2,3; H = 1,7/4,2,201/100,3,12 (binary H fixed)")
    print("Deviation tolerance = 0,1/7,1/2,1; all welfare comparisons passed")


if __name__ == "__main__":
    main()
