"""Finite illustrations of Rainbow.bundle_plan, independent of Lean."""
from collections import Counter
from itertools import combinations
from math import comb


def require(test, msg):
    if not test:
        raise ValueError(msg)


def build(e, x, r):
    """Construct an edge-colour query function on 0,...,x+t-1."""
    t, k = comb(r, 2), len(e)
    require(k > 0 and r >= 2 and t <= k, "size condition")
    require(x >= 8*k*r and x*t >= k*k, "reserve condition")
    require(sum(e) == comb(x+t, 2) and min(e) >= 0, "illegal counts")
    balance = list(e)

    def pay(cost):
        i = max(range(k), key=balance.__getitem__)
        require(balance[i] >= cost, "insufficient balance")
        balance[i] -= cost
        return i

    inside_y = pay(comb(t, 2))
    cuts = [pay(r*(x-(i+1)*r)) for i in range(k)]
    stars = {a: pay(x-a-1) for a in range(k*r, x-1)}
    rows = [pay(t) for _ in range(x)]
    require(sum(balance) == k*t, "wrong reserve")
    # All k cliques shrink in rounds of decreasing star size.
    for degree in range(r-1, 0, -1):
        for i in range(k):
            stars[(i+1)*r-degree-1] = pay(degree)
    require(not any(balance), "unspent edges")

    def edge(a, b):
        if a > b:
            a, b = b, a
        require(0 <= a < b < x+t, "bad edge")
        if a >= x:
            return inside_y
        if b >= x:
            return rows[a]
        i = a // r
        if i < k and b // r != i:
            return cuts[i]
        return stars[a]
    return edge, rows


def samples(k, total):
    q, s = divmod(total, k)
    yield "even", [q + (i < s) for i in range(k)]
    yield "single", [total] + [0] * (k - 1)
    tail = [i*i if i % 3 else 0 for i in range(1, k)]
    yield "irregular", [total - sum(tail)] + tail


def main():
    print("Labelled counts and twin rows / exhaustive unordered-edge readback")
    print("k r t x n sample edges packet_colours")
    for k, r in [(4, 3), (12, 4), (28, 4), (32, 6)]:
        x, t = 8*k*r, comb(r, 2)
        n = x + t
        for label, counts in samples(k, comb(n, 2)):
            edge, rows = build(counts, x, r)
            got = Counter(edge(u, v) for u, v in combinations(range(n), 2))
            require(got == Counter(dict(enumerate(counts))), "histogram mismatch")
            for u in range(x):
                require({edge(v, u) for v in range(x, n)} == {rows[u]},
                        "nonconstant row")
            print(k, r, t, x, n, label, sum(got.values()), len(set(rows)))
    print("PASS finite illustrations")


if __name__ == "__main__":
    main()
