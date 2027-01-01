"""Exact finite tests for Carrying in opposite directions in a Lambert sum."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product


@lru_cache(None)
def w(b, i):
    return F(1, b**i-1)


@lru_cache(None)
def tails(b, i):
    """Strict bounds on the sum of weights after i, from geometric tails."""
    m = i+12
    s = sum(w(b, j) for j in range(i+1, m+1))
    return s+F(1, (b-1)*b**m), s+w(b, m)/(b-1)


def tests_at_cut():
    steps = 0
    for b in range(2, 101):
        D = b*b
        lo, hi = tails(b, 2)
        assert (b-1)*hi < F(1, b) < (D-b+1)*lo
        for n in range(3, 33):
            lo, hi = tails(b, n)
            assert F(1, b**n) < (b-1)*lo < (b-1)*hi < w(b, n)
            assert b*w(b, n)+(b+1)*w(b, n+1) < D*lo
            assert b*(b-1)*hi < b*w(b, n) < (b*(b-1)+1)*lo
            steps += 1
        # The gap at D=b^2+b-2 is contained in the common interval at b^2.
        floor, ceiling = tails(b, 3)
        lower = (b-1)*w(b, 3)+(D-1)*ceiling
        upper = (2*b-1)*w(b, 3)+(b-1)*floor
        assert (b-1)*tails(b, 2)[1] < lower < upper < (D-b+1)*tails(b, 2)[0]
        # Even the enlarged necessary interval misses a first residue.
        a = F(1, b)-(D-2)*ceiling
        z = F(1, b)-(b-1)*floor
        assert a/w(b, 3) > D-b-1 and z/w(b, 3) < D-1
    print("Tail, switch and spacing tests:", steps, "cuts in bases 2 to 100")


def proper(prefix, v):
    return sum(d for i, d in enumerate(prefix, 3) if v % i == 0)


def decide(b, n, y, residue, cap):
    d = residue % b
    while d+b <= cap:
        # All positions are >=3, so u_n is 1 modulo b^2.
        j = d+b
        c = ((residue-j)//b) % b
        if y < j*w(b, n)+(c+1)*w(b, n+1):
            break
        d = j
    return d


def trace(b, bits, cap=None):
    """Apply the rule to an input in arrival order. Leave the last bit as preview."""
    if cap is None:
        cap = b*b
    z = sum(e*b**j for j, e in enumerate(bits))
    y = F(1, b)
    prefix, counts, carries, states = [], [], [0], []
    for n in range(3, len(bits)+2):
        exponent = len(bits)+3-n
        modulus = b**exponent
        r = z % (b*b)
        states.append((y, r))
        d = decide(b, n, y, r, cap)
        new = (z-d*pow(1-b**n, -1, modulus)) % modulus
        assert new % b == 0
        z = new//b
        # Independent column calculation, with all divisors counted directly.
        prefix.append(d)
        f = proper(prefix, n)
        counts.append(f)
        carry, out = divmod(f + carries[-1], b)
        carries.append(carry)
        assert out == bits[n-3]
        c = (bits[n-2] - carry - proper(prefix, n+1)) % b
        assert c == z % b
        y -= d*w(b, n)
        # The next residual digit c is fixed, all later digits are unknown.
        # Check inclusion in the intersection over all those later digits.
        largest = cap - (cap-c) % b
        lo, hi = tails(b, n+1)
        assert c*w(b, n+1)+(b-1)*hi < y
        assert y < largest*w(b, n+1)+(cap-b+1)*lo
    return prefix, counts, carries, states


def all_messages():
    paths = decisions = 0
    for b, length in [(2, 11), (3, 7), (4, 6), (5, 5), (6, 4), (8, 4), (10, 3)]:
        for word in product(range(b), repeat=length):
            trace(b, word)
            paths += 1
            decisions += length-1
    for b in range(2, 21):
        for cap in (b*b, b*b+1, b*b+b+3):
            for digits in ([0]*36, [b-1]*36, [(7*j*j+5*j+3) % b for j in range(36)]):
                trace(b, digits, cap)
                paths += 1
                decisions += 35
    print("Input words including the preview digit:", paths)
    print("Decisions verified by both readings and tail bounds:", decisions)


def worked_example():
    bits = [0, 0, 1, 1, 0, 1]
    word, counts, right, states = trace(2, bits + [0])
    assert word == [2, 1, 2, 4, 1, 2]
    assert trace(2, bits + [1])[0] == word[:-1]+[0]
    assert counts == [2, 1, 2, 6, 1, 3]
    assert right == [0, 1, 1, 1, 3, 2, 2]
    assert sum(e<<j for j,e in enumerate(counts)) % 64 == 44
    assert [y for y,_ in states] == [
        F(1,2), F(3,14), F(31,210), F(541,6510), F(383,19530), F(29111,2480310)]
    assert [r for _,r in states] == [0, 1, 2, 2, 1, 2]
    y = states[-1][0]
    assert F(2,255)+F(1,511) < y < F(2,255)+F(2,511)
    # For a continuation of sum 1/2 the carry from beyond n is
    # 2^n times the part of the ordinary sum strictly beyond column n.
    left = [2]
    for f in counts:
        left.append(2*left[-1]-f)
    assert left == [2, 2, 3, 4, 2, 3, 3]
    print("First six multiplicities:", *word)
    print("Ordinary carries at the seven cuts:", *left)
    print("Column counts:", *counts)
    print("Reverse carries at the seven cuts:", *right)
    print("Message:", *bits)


def raw_outputs(b, word):
    # Integer truncations through position len(word)+2, without rounding.
    values = [proper(word, j) for j in range(3, len(word)+3)]
    return tuple(sum(u*b**i for i,u in enumerate(row))
                 for row in (values[::-1], values))


def exchanges():
    count = 0
    for b in range(2, 51):
        h = b*b-b+1
        for n in (12, 19, 40, 87):
            for start in range(n//2+1, n-2):
                first = [(j*j+7*j+13) % (b*b) for j in range(3, n+1)]
                last = first.copy()
                first[start-3:start+1] = [b, 0, 0, b]
                last[start-3:start+1] = [0, h, h, 0]
                assert raw_outputs(b, first) == raw_outputs(b, last)
                count += 1
    print("Paired raw integer identities:", count)


def joint_blocks():
    """Count all pairs of evaluations by direct enumeration of four entries."""
    for b in range(2, 6):
        q = b*b
        h = q-b+1
        pairs = set()
        excluded = 0
        for l, r, t, u in product(range(q), repeat=4):
            x = ((l*b+r)*b+t)*b+u
            y = ((u*b+t)*b+r)*b+l
            pairs.add((x,y))
            if min(l,u) >= b and max(r,t) <= b-2:
                new = (l-b,r+h,t+h,u-b)
                assert min(new)>=0 and max(new)<q
                assert x == sum(d*b**i for i,d in enumerate(reversed(new)))
                assert y == sum(d*b**i for i,d in enumerate(new))
                excluded += 1
        assert excluded == b*b*(b-1)**4 and len(pairs) == b**8-excluded
        print("Base",b,"excluded blocks",excluded,"distinct pairs",len(pairs))
    # H(1/75000) < (1 + log(75000))/75000. The elementary inequality
    # exp(1) > 8/3 gives log(75000) < 12 without evaluating logarithms.
    assert F(8,3)**12 > 75000
    assert F(13,75000) < F(1,90*2**6)
    print("Binary entropy bound: 13/75000 < 1/5760")


def certificates():
    """Reproduce each no-preview obstruction directly from the incoming digits."""
    trials = [
        (2, "001101", [2,1,2,4,1], [0,1,1,3,3,3],
         [(1,2),(1,2),(2,3),(3,4),(0,1),(1,1)]),
        (3, "010021", [6,5,7,6,3], [0,2,2,9,5,7],
         [(5,7),(5,7),(6,8),(5,7),(3,5),(7,8)]),
        (4, "02032220112", [12,11,13,11,12,15,7,1,12,11],
         [0,3,3,16,6,15,19,19,5,38,12],
         [(11,14),(11,14),(12,15),(11,14),(12,15),(13,16),
          (4,7),(0,3),(11,14),(8,11),(3,5)])
    ]
    for b, message, forced, expected_g, intervals in trials:
        cap = b*b+b-2
        prefix = []
        carry = 0
        print("Base",b,"cap",cap,"message",message)
        print("Column, ordinary remainder, passing digits, prior units, requested, possible")
        for i, symbol in enumerate(message):
            n = i+3
            y = F(1,b)-sum(d*w(b,j) for j,d in enumerate(prefix,3))
            g = carry + proper(prefix,n)
            assert g == expected_g[i]
            candidates = [d for d in range(cap+1)
                          if 1 < b**n*(y-d*w(b,n)) < b+1+F(b,b**(n+1)-1)]
            left, right = intervals[i]
            assert candidates == list(range(left,right+1))
            choices = [d for d in candidates if (g+d) % b == int(symbol)]
            print(n,y,candidates,g,symbol,choices)
            if i == len(message)-1:
                assert not choices and prefix == forced
                break
            assert choices == [forced[i]]
            prefix.append(choices[0])
            carry = (g+choices[0])//b
            # Compute the reverse residue via the original weights as well.
            mod = b**len(prefix)
            residue = sum(d*b**(j-3)*pow(1-b**j,-1,mod)
                          for j,d in enumerate(prefix,3)) % mod
            assert residue == sum(int(e)*b**j for j,e in enumerate(message[:i+1]))
        # One future digit suffices for both continuations.
        for e in range(b):
            trace(b,list(map(int,message))+[e],cap=b*b)
        print("Minimum without advance notice:", cap+1)


def partition(n):
    """Five marked bands plus a subdivision of every gap at powers of two."""
    marked = {h: (5*n//(6*h)+1, n//h) for h in range(1,6)}
    bands = []
    first = 3
    for h in range(5,0,-1):
        l,r = marked[h]
        assert first <= l <= r
        while first < l:
            stop = min(l-1,(1 << first.bit_length())-1)
            bands.append((first,stop))
            first = stop+1
        bands.append((l,r))
        first = r+1
    assert first == n+1 and all(r < 2*l for l,r in bands)
    assert sum(r-l+1 for l,r in bands) == n-2
    for h,(l,r) in marked.items():
        for v in range(l,r+1):
            for k in range(2,6):
                if v % k == 0:
                    d = v//k
                    if k*h >= 6:
                        assert 6*d <= n
                    else:
                        a,z = marked[k*h]
                        assert a <= d <= z
    return bands


def layout(n,sigma):
    patterns = {2:(2,3,2,5),25:(5,2,3,2)}
    starts = [q for q in range(5*n//6+2,n-3) if q%30 in patterns]
    indices = []
    for q in starts:
        for j,p in enumerate(patterns[q%30]):
            image = q+j
            source, rem = divmod(image,p)
            assert rem == 0 and 5*n < 6*p*source <= 6*n
            assert 5*n < 6*(image-sigma) <= 6*n
            indices.append((image,source,image-sigma))
    if n == 120:
        assert starts == [115] and [e[1] for e in indices] == [23,58,39,59]
    if n == 192:
        assert starts == [175,182]
    indices.sort(reverse=(sigma == 1))
    sources = [d for q,d,t in indices]
    targets = [t for q,d,t in indices]
    assert len(set(sources+targets)) == 2*len(sources)
    assert all(2*t>n for t in targets)
    # Each band uses its own input carry. All other entries, including
    # positions in the intervening gaps, are actually recomputed.
    orders = [range(r,l-1,-1) if sigma==1 else range(l,r+1) for l,r in partition(n)]
    multiples = [() for _ in range(n+1)]
    for d in range(3,n+1):
        multiples[d] = tuple(range(2*d,n+1,d))
    return sources,targets,orders,multiples


def recover_lows(b,high,outputs,entry,orders,multiples):
    n = len(high)-1
    proper_sums = [0]*(n+1)
    low = [0]*(n+1)
    for order in orders:
        carry = entry[order[0]]
        for v in order:
            t = carry+proper_sums[v]
            low[v] = (outputs[v]-t) % b
            a = b*high[v]+low[v]
            carry = (t+a)//b
            for m in multiples[v]:
                proper_sums[m] += a
    return low


def exhaustive(b,n,sigma,salt):
    sources,targets,orders,multiples = layout(n,sigma)
    high = [(i*i + salt*i + i//5 + 3) % b for i in range(n+1)]
    outputs = [(i**3 + i//4 + salt) % b for i in range(n+1)]
    entry = {row[0]:(salt*row[0]+row[0]**2) % (2*b) for row in orders}
    seen = set()
    constants = {}
    for trial in product(range(b), repeat=len(sources)):
        for d,h in zip(sources,trial):
            high[d] = h
        low = recover_lows(b,high,outputs,entry,orders,multiples)
        answer = tuple(low[t] for t in targets)
        # For each earlier prefix the first completion in lexicographic order
        # has a zero suffix. All later completions must give this same constant.
        for j,e in enumerate(answer):
            key = trial[:j]
            if key not in constants:
                assert not any(trial[j:])
                constants[key] = e
            assert (e+trial[j]) % b == constants[key]
        assert answer not in seen
        seen.add(answer)
    assert len(seen)==b**len(sources)
    return len(seen)


def sequential(b,n,sigma,seed):
    """Recover the high digits in order on a complete record with real carries."""
    sources,targets,orders,multiples = layout(n,sigma)
    # Deterministic test inputs, including positions away from the five bands.
    record = [0]*3
    for _ in range(n-2):
        seed = (48271*seed) % 2147483647
        record.append(seed % (b*b))
    counts = [0]*(n+1)
    for i in range(3,n+1):
        for j in range(i,n+1,i):
            counts[j] += record[i]
    outputs,entry = [0]*(n+1),{}
    carry = 0
    for i in (range(n,2,-1) if sigma==1 else range(3,n+1)):
        entry[i] = carry
        carry,outputs[i] = divmod(carry+counts[i],b)
    entry = {order[0]:entry[order[0]] for order in orders}
    high = [a//b for a in record]
    saved = [record[t] % b for t in targets]
    for d in sources:
        high[d] = 0
    for d,t,e in zip(sources,targets,saved):
        predicted = recover_lows(b,high,outputs,entry,orders,multiples)
        high[d] = (predicted[t]-e) % b
    low = recover_lows(b,high,outputs,entry,orders,multiples)
    assert [h*b+l for h,l in zip(high,low)] == record
    return len(sources)


def check_injection():
    assignments = 0
    digits = 0
    for sigma, name in ((1,'left'),(-1,'right')):
        one = sum(exhaustive(b,120,sigma,b+3) for b in range(2,10))
        two = sum(exhaustive(b,192,sigma,b+4) for b in range(2,5))
        print(name, "single-window assignments",one,"two-window assignments",two)
        assignments += one+two
        for b in (2,3,4,5,6,10,24):
            for n in (120,192,720,1807):
                digits += sequential(b,n,sigma,b+n)
    print("High-digit assignments tested:", assignments)
    print("Digits recovered sequentially from complete records:", digits)


def boundary_classes():
    # Check the rational comparisons behind the online rules
    # on a finite range of bases and indices. After capping the next digit,
    # both the min and max for the known next residue are checked.
    tests = 0
    for b in range(2,11):
        for cap in (b*b, b*b+1, b*b+b-1):
            for n in range(3,11):
                lo, hi = tails(b,n+1)
                for d in range(cap-b+1):
                    for c in range(b):
                        # c is the next residue after taking d+b. The other
                        # choice, d, leaves c+u_n = c+1 modulo b.
                        largest = cap - (cap-c-1) % b
                        switch = (d+b)*w(b,n)+(c+1)*w(b,n+1)
                        assert (d+b)*w(b,n)+c*w(b,n+1)+(b-1)*hi < switch
                        assert switch < d*w(b,n)+largest*w(b,n+1)+(cap-b+1)*lo
                        tests += 1
    print("Individual adjacent switches:", tests)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    tests_at_cut()
    worked_example()
    certificates()
    all_messages()
    boundary_classes()
    exchanges()
    joint_blocks()
    check_injection()
    print("All finite checks passed.")
