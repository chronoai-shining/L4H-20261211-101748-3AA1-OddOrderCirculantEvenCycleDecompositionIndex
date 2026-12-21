# SPDX-License-Identifier: Apache-2.0

from collections import Counter
from itertools import combinations
from math import gcd


def max_component_order(order, jumps):
    best = 0
    for indices in combinations(range(4), 2):
        spanning = [jumps[i] for i in indices]
        if gcd(order, *spanning) == 1:
            complementary = [jump for i, jump in enumerate(jumps) if i not in indices]
            best = max(best, order // gcd(order, *complementary))
    return best


expected = {
    65: (35945, 0, 0),
    69: (46046, 0, 0),
    75: (65515, 50, 0),
    77: (73810, 0, 0),
    81: (90675, 0, 0),
    85: (111860, 0, 0),
    87: (122409, 0, 0),
    91: (148980, 0, 0),
    95: (178239, 0, 0),
    99: (210055, 0, 0),
    105: (268100, 72, 9),
}

print("order connected only_five no_connected_pair")
for order, totals in expected.items():
    counts = Counter()
    for jumps in combinations(range(1, (order + 1) // 2), 4):
        if gcd(order, *jumps) != 1:
            continue
        component_order = max_component_order(order, jumps)
        assert component_order in (0, 5) or component_order >= 7
        if order == 75:
            residual_shape = (
                15 in jumps
                and 30 in jumps
                and any(gcd(jump, 15) == 3 for jump in jumps)
                and any(gcd(jump, 15) == 5 for jump in jumps)
            )
            assert (component_order < 7) == residual_shape
        counts[component_order] += 1
    observed = (sum(counts.values()), counts[5], counts[0])
    assert observed == totals, (order, observed)
    print(order, *observed)
