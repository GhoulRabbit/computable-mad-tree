"""Finite regression tests for the constructions in Sections 2, 4 and 5.

Run python check_finite.py under Python 3.10 or later. Uses only the standard
library. These exhaust finite instances of the stated checks, not the infinite
tree or randomness arguments.
"""
from fractions import Fraction
from itertools import combinations, product
from functools import reduce
from operator import or_

def masks(n):
    return range(1 << n)

def contained(a, b):
    return a & ~b == 0

def unions(paths, k):
    return {reduce(or_, row, 0) for row in product(paths, repeat=k)}

def certificates():
    # Include trees with arbitrary extra nodes at a testing level.
    count = 0
    for n in range(1, 5):
        for width in range(1, min(4, 1 << n) + 1):
            for nodes in combinations(masks(n), width):
                for k in (1, 2, 3):
                    uk = unions(nodes, k)
                    u2 = {s | t for s in uk for t in uk}
                    for s in masks(n):
                        if any(contained(s, u) for u in u2):
                            continue
                        h = {s & ~u for u in uk}
                        assert 0 not in h
                        assert all(any(t & u == 0 for t in h) for u in uk)
                        assert all(not contained(t, u) for u in uk for t in h)
                        count += 1
    assert count
    return count

def block_example():
    # k+1 groups of k+1 paths. Give each path a private point in
    # the corresponding block and allow a shared finite prefix.
    count = 0
    for k in (1, 2, 3):
        paths = tuple(1 | 1 << (i + 1) for i in range((k+1)**2))
        blocks = [((1 << (k+1))-1) << (1+i*(k+1)) for i in range(k+1)]
        for u in unions(paths, k):
            assert not any(contained(t, u) for t in blocks)
            assert any(not (t & u) for t in blocks)
            count += 1
    return count

def codes():
    # Vary the dyadic upper bounds. Check greedy completion, exact
    # alignment, and the partition of the longest word level.
    count = 0
    for lengths in product(range(1, 5), repeat=7):
        if sum(1 << (4-n) for n in lengths) < 16:
            continue
        end = 0
        prefixes = []
        for n in sorted(lengths):
            unit = 1 << (4-n)
            assert end % unit == 0
            prefixes.append((n, end // unit))
            end += unit
            if end == 16:
                break
        assert end == 16
        for x in masks(4):
            assert sum(x >> (4-n) == word for n, word in prefixes) == 1
        count += 1
    return count

def weights():
    count = 0
    for f in product(range(1, 5), repeat=4):
        lengths = [1]
        weights, index = [], []
        while len(weights) < 8:
            j, d, start = len(lengths), lengths[-1], len(weights)
            weights += [Fraction(1, j*d)] * d
            index += [j] * d
            lengths.append(max([d] + [f[x % 4] for x in range(start, start+d)]))
        for s in range(1, 256):
            a = (s & -s).bit_length() - 1
            if s.bit_count() > f[a % 4]:
                continue
            j = index[a]
            actual = sum(weights[x] for x in range(8) if s >> x & 1)
            assert actual <= Fraction(1, j) + Fraction(1, j+1)
            count += 1
    return count

def backlog():
    # Positions 1,...,6. Stages through 8 also permit late issues.
    # The hereditary test class is |s| <= min(s) for s nonempty.
    def admissible(s):
        return not s or s.bit_count() <= (s & -s).bit_length() - 1
    def schedules(row, bound, last):
        yield row
        for stage in range(last+1, 9):
            for bits in range(1, 64):
                s = bits << 1
                if s & ((1 << (bound+1))-1) or not admissible(s):
                    continue
                yield from schedules(row+[(stage, s)], max(stage, s.bit_length()-1), stage)
    count = 0
    for row in schedules([], 0, -1):
        u = sum(s for _,s in row)
        for y in range(9):
            past = sum(s for a,s in row if a <= y)
            future = [s for a,s in row if a > y and s & ((1 << (y+1))-1)]
            assert len(future) <= 1
            e = u & ((1 << (y+1))-1) & ~past
            assert admissible(e)
            if past:
                assert u & ((1 << past.bit_length())-1) == past
            count += 1
    # Omitting the issue-stage cutoff breaks the finite condition.
    assert admissible(2) and admissible(4) and not admissible(2 | 4)
    return count

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions are active.")
    for check in (certificates, block_example, codes, weights, backlog):
        print(check.__name__, check())
