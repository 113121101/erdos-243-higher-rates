"""Independent arithmetic check of Tables 1 and 2. Python 3.10+, standard library only.
Runs without Lean, the witness generator, or its packed data. Run without -O.
"""
from math import isqrt, prod

BLOCKS = [
    (49, 55, 37, 41, 43, 47),
    (56, 61, 41, 43, 47, 53),
    (62, 64, 43, 47, 53, 59),
    (65, 70, 47, 53, 59, 61),
    (71, 79, 53, 59, 61, 67),
    (80, 91, 61, 67, 71, 73),
    (92, 109, 73, 79, 83, 89),
    (110, 145, 97, 101, 103, 107),
    (146, 190, 127, 131, 137, 139),
    (191, 250, 167, 173, 179, 181),
    (251, 343, 229, 233, 239, 241),
    (344, 469, 313, 317, 331, 337),
    (470, 685, 457, 461, 463, 467),
    (686, 991, 661, 673, 677, 683),
    (992, 1450, 967, 971, 977, 983),
    (1451, 2143, 1429, 1433, 1439, 1447),
    (2144, 3193, 2129, 2131, 2137, 2141),
    (3194, 4753, 3169, 3181, 3187, 3191),
    (4754, 7084, 4723, 4729, 4733, 4751),
    (7085, 10564, 7043, 7057, 7069, 7079),
    (10565, 15769, 10513, 10529, 10531, 10559),
]
DIVISORS = [
    2, 30, 2, 70, 10, 42, 14, 42, 42, 770, 66, 858, 286, 546, 286,
    4862, 442, 1938, 8398, 13566, 49742, 74290, 14858, 13110, 74290, 1794, 690, 121394, 20010, 124062,
    41354, 296670, 5394, 1681130, 458490, 199578, 332630, 199578, 199578, 1363783, 282162, 2022161, 2022161, 391386, 391386,
]


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))


def forbidden(d, m):
    # Pascal addition only. Inspect all windows starting at j = 0,...,256.
    row = [1] + [0] * d
    values = []
    for _ in range(260):
        values.append(row[d])
        for i in range(d, 0, -1):
            row[i] = (row[i] + row[i - 1]) % m
    for r in range(1, m):
        v = [(1 + r * c) % m for c in values]
        for j in range(257):
            x, y, z, w = v[j:j+4]
            if y == 0 and all((z + s*s*x) % m for s in range(m)):
                yield r
                break
            if z == 0 and m <= 19:
                # Enumerate the shared multiplier first, then its predecessor.
                if not any((z + a*a*x - (a+s)*y) % m == 0
                           for s in range(m) if (w + s*s*y) % m == 0
                           for a in range(m)):
                    yield r
                    break


def run():
    if not __debug__:
        raise RuntimeError("Assertions required")
    lo = 49
    for left, right, *ps in BLOCKS:
        assert left == lo and left <= right
        assert len(set(ps)) == 4 and all(prime(p) for p in ps)
        assert 2 * right < 3 * min(ps) and max(ps) <= left - 2
        assert prod(ps) > 2 * right**3
        lo = right + 1
    assert lo > 12001 and len(BLOCKS) == 21 and len(DIVISORS) == 45
    print("Prime blocks:", len(BLOCKS), "through", lo - 1)
    total = residual = 0
    for d, divisor in enumerate(DIVISORS, 4):
        limit = 2 * d**3
        total += 2 * limit
        # Position i represents t = i - limit. Delete the origin explicitly.
        active = bytearray([1]) * (2 * limit + 1)
        active[limit] = 0
        factors = [p for p in range(2, d + 7) if divisor % p == 0 and prime(p)]
        assert prod(factors) == divisor
        for p in factors:
            assert (2*d < 3*p and p <= d-2) or len(set(forbidden(d, p))) == p-1
            for r in range(1, p):
                start = (r + limit) % p
                active[start::p] = bytes(len(active[start::p]))
        left = [i-limit for i, bit in enumerate(active) if bit]
        assert left == [t for t in range(-limit, limit+1) if t and t % divisor == 0]
        residual += len(left)
        for m in range(2, 128):
            if not left:
                break
            if (prime(m) or m == 9) and divisor % m:
                bad = set(forbidden(d, m))
                left = [t for t in left if t % m not in bad]
        assert not left, (d, left)
        print(d, divisor, 2 * (limit // divisor), len(left), sep=",")
    assert (total, residual) == (5531760, 2162)
    print("All signed candidates:", total, "after divisibility:", residual, "remaining: 0")


if __name__ == "__main__":
    run()
