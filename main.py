import os
from math import gcd, isqrt, lcm

# Odd primes up to 997, grouped into 3 product chunks for fast C-level gcd pre-filtering.
_P1 = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
_P2 = (
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
    191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
    281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
)
_P3 = (
    389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
    491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601,
    607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
    719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
    829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947,
    953, 967, 971, 977, 983, 991, 997,
)
_PROD1 = 1152783981972759212376551073665878035
_PROD2 = 285662583228942285714172196644174241935700612416015914406948727812812025957277115219847204181597220460197881326193034859
_PROD3 = 29744775788236785471893048936072378871919901654214263630428283424088517195090357915774399797281090660950454773104677346737982719383625802873395938796342488162164242263897403403141219395838896923335346274084534211181317691779968609654540916015388798404839750907
_CHUNKS = ((_PROD1, _P1), (_PROD2, _P2), (_PROD3, _P3))
_SMALL_LIMIT_SQ = 1009 * 1009


def _is_prime(n: int) -> bool:
    # Assumes all prime factors <= 997 have already been stripped from n.
    if n < _SMALL_LIMIT_SQ:
        return n > 1
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    if n < 4759123141:
        bases = (2, 7, 61)
    elif n < 1122004669633:
        bases = (2, 13, 23, 1662803)
    else:
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    for a in bases:
        if a >= n:
            a %= n
            if a == 0:
                continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


_PM1_EXP = 0
_PM1_FIRST = 0
_PM1_GAPS: tuple[int, ...] = ()


def _init_pm1() -> None:
    global _PM1_EXP, _PM1_FIRST, _PM1_GAPS
    _PM1_EXP = lcm(*range(2, 1025))
    sieve = bytearray([1]) * 4097
    sieve[0] = sieve[1] = 0
    for i in range(2, 65):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    primes = [p for p in range(1025, 4097) if sieve[p]]
    _PM1_FIRST = primes[0]
    _PM1_GAPS = tuple(primes[i] - primes[i - 1] for i in range(1, len(primes)))


def _pm1_probe(n: int) -> int:
    if not _PM1_EXP:
        _init_pm1()
    _gcd = gcd
    a = pow(2, _PM1_EXP, n)
    g = _gcd(a - 1, n)
    if 1 < g < n:
        return g
    if g != 1:
        return 0
    # Stage 2: primes in (1024, 4096] via prime-gap powers of a
    a2 = (a * a) % n
    gap_pows: dict[int, int] = {}
    cur = pow(a, _PM1_FIRST, n)
    q = cur - 1
    batch_start_cur = cur
    batch_start_idx = 0
    gaps = _PM1_GAPS
    ngaps = len(gaps)
    for idx, d in enumerate(gaps):
        step = gap_pows.get(d)
        if step is None:
            step = pow(a2, d >> 1, n)
            gap_pows[d] = step
        cur = (cur * step) % n
        q = (q * (cur - 1)) % n
        if (idx & 31) == 31 or idx == ngaps - 1:
            g = _gcd(q, n)
            if 1 < g < n:
                return g
            if g == n:
                bc = batch_start_cur
                if batch_start_idx == 0:
                    bg = _gcd(bc - 1, n)
                    if 1 < bg < n:
                        return bg
                for j in range(batch_start_idx, idx + 1):
                    bc = (bc * gap_pows[gaps[j]]) % n
                    bg = _gcd(bc - 1, n)
                    if 1 < bg < n:
                        return bg
                return 0
            q = 1
            batch_start_cur = cur
            batch_start_idx = idx + 1
    return 0


def _brent(n: int) -> int:
    if (n & 1) == 0:
        return 2
    c = 1
    _gcd = gcd
    pm1_done = False
    while True:
        y = 2
        r = 1
        q = 1
        g = 1
        ys = 2
        x = 2
        while g == 1 and r <= 131072:
            if not pm1_done and c == 1 and r == 2048 and n >= (1 << 43):
                pm1_done = True
                d = _pm1_probe(n)
                if d:
                    return d
            x = y
            for _ in range(r >> 4):
                y = (y * y + c) % n; y = (y * y + c) % n
                y = (y * y + c) % n; y = (y * y + c) % n
                y = (y * y + c) % n; y = (y * y + c) % n
                y = (y * y + c) % n; y = (y * y + c) % n
                y = (y * y + c) % n; y = (y * y + c) % n
                y = (y * y + c) % n; y = (y * y + c) % n
                y = (y * y + c) % n; y = (y * y + c) % n
                y = (y * y + c) % n; y = (y * y + c) % n
            for _ in range(r & 15):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = 128 if r - k > 128 else r - k
                for _ in range(lim >> 2):
                    y = (y * y + c) % n; d1 = x - y
                    y = (y * y + c) % n; d2 = x - y
                    y = (y * y + c) % n; d3 = x - y
                    y = (y * y + c) % n; d4 = x - y
                    q = (q * ((d1 * d2 * d3 * d4) % n)) % n
                for _ in range(lim & 3):
                    y = (y * y + c) % n
                    q = (q * (x - y)) % n
                g = _gcd(q, n)
                k += 128
            r <<= 1
        if g == n:
            while True:
                ys = (ys * ys + c) % n
                g = _gcd(x - ys, n)
                if g > 1:
                    break
        if 1 < g < n:
            return g
        c += 1


def solve() -> None:
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    in_name = None
    for name in os.listdir(in_dir):
        if name.endswith(".in"):
            in_name = name
            break
    if in_name is None:
        return

    with open(os.path.join(in_dir, in_name), "rb") as f:
        tokens = f.read().split()

    n_cases = int(tokens[0])
    nums = [int(t) for t in tokens[1 : 1 + n_cases]]

    chunks = _CHUNKS
    _gcd = gcd
    _isqrt = isqrt
    is_prime = _is_prime
    brent = _brent
    cache: dict[int, int] = {}
    out: list[str] = []

    for orig in nums:
        cached = cache.get(orig)
        if cached is not None:
            out.append(str(cached))
            continue

        n = orig
        tz = (n & -n).bit_length() - 1
        if tz:
            n >>= tz
            ans = (1 << (tz + 1)) - 1
        else:
            ans = 1

        if n > 1:
            for prod, primes in chunks:
                g = _gcd(n, prod)
                if g > 1:
                    for p in primes:
                        if g % p == 0:
                            g //= p
                            n //= p
                            term = 1 + p
                            pk = p
                            while n % p == 0:
                                n //= p
                                pk *= p
                                term += pk
                            ans *= term
                            if g == 1:
                                break
                    if n == 1:
                        break

        if n > 1:
            if is_prime(n):
                ans *= n + 1
            else:
                factors: dict[int, int] = {}
                stack: list[tuple[int, int]] = [(n, 1)]
                while stack:
                    m, mult = stack.pop()
                    if m == 1:
                        continue
                    if is_prime(m):
                        factors[m] = factors.get(m, 0) + mult
                        continue
                    r = _isqrt(m)
                    if r * r == m:
                        stack.append((r, mult << 1))
                        continue
                    # Exact Hart one-line multipliers k = 1..16 with mod-16 QR filter
                    a = r + 1
                    b2 = a * a - m
                    if (0x0213 >> (b2 & 15)) & 1:
                        b = _isqrt(b2)
                        if b * b == b2:
                            d = _gcd(a - b, m)
                            if 1 < d < m:
                                stack.append((d, mult))
                                stack.append((m // d, mult))
                                continue
                    found = 0
                    for hk in (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16):
                        km = hk * m
                        s = _isqrt(km)
                        if s * s == km:
                            d = _gcd(s, m)
                            if 1 < d < m:
                                found = d
                                break
                        a = s + 1
                        b2 = a * a - km
                        if (0x0213 >> (b2 & 15)) & 1:
                            b = _isqrt(b2)
                            if b * b == b2:
                                d = _gcd(a - b, m)
                                if 1 < d < m:
                                    found = d
                                    break
                    if found:
                        stack.append((found, mult))
                        stack.append((m // found, mult))
                        continue
                    d = brent(m)
                    stack.append((d, mult))
                    stack.append((m // d, mult))
                for p, e in factors.items():
                    if e == 1:
                        ans *= p + 1
                    elif e == 2:
                        ans *= 1 + p + p * p
                    else:
                        ans *= (pow(p, e + 1) - 1) // (p - 1)

        cache[orig] = ans
        out.append(str(ans))

    out_path = os.path.join(out_dir, in_name[:-3] + ".out")
    with open(out_path, "wb") as f:
        f.write(("\n".join(out) + "\n").encode("ascii"))


if __name__ == "__main__":
    solve()
