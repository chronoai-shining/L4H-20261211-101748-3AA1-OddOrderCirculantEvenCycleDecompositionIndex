# SPDX-License-Identifier: Apache-2.0

from collections import Counter
from itertools import combinations, product
from math import gcd

def pairings(steps):
    a, b, c, d = steps
    return (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c)))

def normalized_squares(a, b):
    increments = [a, -a, b, -b]
    for e1, e2, e3 in product(increments, repeat=3):
        square = (0, e1 % 65, (e1 + e2) % 65, (e1 + e2 + e3) % 65)
        if len(set(square)) == 4 and any((square[-1] + e4) % 65 == 0 for e4 in increments):
            yield square

disconnected, paired, layered, unresolved_by_prior_count = 0, 0, 0, 0
for steps in combinations(range(1, 33), 4):
    if gcd(65, *steps) != 1:
        disconnected += 1
        continue
    if any(gcd(65, *left) == gcd(65, *right) == 1 for left, right in pairings(steps)):
        paired += 1
        continue
    internal = [x for x in steps if x % 5 == 0]
    external = [x for x in steps if x % 5 != 0]
    assert len(internal) == 3 and len(external) == 1
    assert all(gcd(x // 5, 13) == 1 for x in internal)
    assert all(gcd(65, x, external[0]) == 1 for x in internal)
    layered += 1
    if external[0] in (13, 26):
        unresolved_by_prior_count += 1

square_count = 0
for a in range(5, 33, 5):
    for b in range(1, 33):
        if b % 5 == 0:
            continue
        squares = list(normalized_squares(a, b))
        assert squares
        square_count += len(squares)
        for square in squares:
            assert max(Counter(x % 5 for x in square).values()) <= 2

assert (disconnected, paired, layered, unresolved_by_prior_count) == (15, 35425, 520, 40)
print(f'{paired} paired-connected and {layered} layered cases among 35945 connected jump sets.')
print(f'The layered class includes all {unresolved_by_prior_count} cases with three multiples of 5 and one of 13.')
print(f'{square_count} normalized four-cycles checked across the 156 two-jump factors.')
