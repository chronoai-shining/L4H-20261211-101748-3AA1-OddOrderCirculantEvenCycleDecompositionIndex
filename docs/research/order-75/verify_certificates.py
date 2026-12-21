# SPDX-License-Identifier: Apache-2.0

from collections import Counter
from itertools import combinations
import json
from math import gcd
from pathlib import Path


ORDER = 75


def normalize_step(step):
    step %= ORDER
    return min(step, ORDER - step)


def verify(jumps, cycles):
    assert len(jumps) == 4 and gcd(ORDER, *jumps) == 1
    expected = {
        (u, v)
        for u, v in combinations(range(ORDER), 2)
        if normalize_step(v - u) in jumps
    }
    assert len(expected) == 300
    used_by_color = [set() for _ in range(5)]
    observed = Counter()
    for cycle in cycles:
        color = cycle["color"]
        vertices = cycle["vertices"]
        assert 0 <= color < 5
        assert len(vertices) >= 4 and len(vertices) % 2 == 0
        assert len(vertices) == len(set(vertices))
        assert all(0 <= v < ORDER for v in vertices)
        assert used_by_color[color].isdisjoint(vertices)
        used_by_color[color].update(vertices)
        for u, v in zip(vertices, vertices[1:] + vertices[:1]):
            observed[tuple(sorted((u, v)))] += 1
    assert observed == Counter(expected)


def verify_all():
    residual = {
        tuple(sorted((15, 30, a, b)))
        for a, b in combinations(range(1, 38), 2)
        if {gcd(a, 15), gcd(b, 15)} == {3, 5}
    }
    covered = set()
    for path in sorted(Path(__file__).resolve().parent.glob("order75-*.json")):
        data = json.loads(path.read_text())
        assert data["order"] == ORDER
        orbit = set()
        for unit in range(1, ORDER):
            if gcd(unit, ORDER) != 1:
                continue
            jumps = tuple(sorted(normalize_step(unit * j) for j in data["jumps"]))
            cycles = [
                {"color": cycle["color"],
                 "vertices": [unit * v % ORDER for v in cycle["vertices"]]}
                for cycle in data["cycles"]
            ]
            verify(jumps, cycles)
            orbit.add(jumps)
        assert orbit.isdisjoint(covered)
        covered.update(orbit)
        print(tuple(data["jumps"]), len(orbit), "jump sets verified")
    assert len(residual) == 50 and covered == residual
    print("All 50 residual jump sets have verified decompositions.")


if __name__ == "__main__":
    verify_all()
