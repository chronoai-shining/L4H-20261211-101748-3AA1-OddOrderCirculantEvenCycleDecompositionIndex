# SPDX-License-Identifier: Apache-2.0

from collections import Counter
from itertools import combinations
import json
from math import gcd
from pathlib import Path


ORDER = 105
REPRESENTATIVES = {
    (3, 7, 21, 42): 24,
    (3, 14, 21, 42): 24,
    (3, 21, 35, 42): 12,
    (7, 15, 21, 42): 12,
    (15, 21, 30, 35): 6,
    (15, 21, 35, 42): 3,
}


def positive_step(step):
    step %= ORDER
    return min(step, ORDER - step)


def residual_cases():
    residual = {}
    connected_count = 0
    for jumps in combinations(range(1, 53), 4):
        if gcd(ORDER, *jumps) != 1:
            continue
        connected_count += 1
        component_orders = []
        for first, second in combinations(jumps, 2):
            if gcd(ORDER, first, second) == 1:
                complement = set(jumps) - {first, second}
                component_orders.append(ORDER // gcd(ORDER, *complement))
        best = max(component_orders, default=0)
        if best < 7:
            residual[jumps] = best
    assert connected_count == 268100
    assert Counter(residual.values()) == Counter({0: 9, 5: 72})
    return residual


def verify_witness(jumps, cycles, unit):
    expected = {
        (u, v) for u, v in combinations(range(ORDER), 2)
        if positive_step(v - u) in jumps
    }
    assert len(expected) == 420
    covered = Counter()
    used_by_color = [set() for _ in range(5)]
    for cycle in cycles:
        color = cycle["color"]
        original = cycle["vertices"]
        assert 0 <= color < 5 and all(0 <= v < ORDER for v in original)
        vertices = [unit * v % ORDER for v in original]
        assert len(vertices) >= 4 and len(vertices) % 2 == 0
        assert len(vertices) == len(set(vertices))
        assert used_by_color[color].isdisjoint(vertices)
        used_by_color[color].update(vertices)
        for u, v in zip(vertices, vertices[1:] + vertices[:1]):
            covered[tuple(sorted((u, v)))] += 1
    assert covered == Counter(expected)


def verify_all():
    residual = residual_cases()
    covered = set()
    for representative, expected_size in REPRESENTATIVES.items():
        name = "order105-" + "-".join(map(str, representative)) + ".json"
        path = Path(__file__).resolve().parent / name
        data = json.loads(path.read_text())
        assert data["order"] == ORDER and tuple(data["jumps"]) == representative
        orbit = set()
        for unit in range(1, ORDER):
            if gcd(unit, ORDER) != 1:
                continue
            jumps = tuple(sorted(positive_step(unit * j) for j in representative))
            verify_witness(jumps, data["cycles"], unit)
            orbit.add(jumps)
        assert len(orbit) == expected_size and orbit.isdisjoint(covered)
        assert all(residual[jumps] == residual[representative] for jumps in orbit)
        covered.update(orbit)
        print(representative, len(orbit), "jump sets verified")
    assert covered == residual.keys()
    print("81 residual jump sets verified, including nine without a connected pair.")


if __name__ == "__main__":
    verify_all()
