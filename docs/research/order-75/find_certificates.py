# SPDX-License-Identifier: Apache-2.0

from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def find_decomposition(order, jumps, solver_name):
    edges = sorted({
        tuple(sorted((v, (v + step) % order)))
        for v in range(order)
        for step in jumps
    })
    variables = IDPool()
    formula = CNF()
    incidence = defaultdict(list)
    color_variables = {}
    for edge in edges:
        u, v = edge
        palette = []
        for color in range(5):
            selected = variables.id(("edge", edge, color))
            u_side = variables.id(("side", u, color))
            v_side = variables.id(("side", v, color))
            formula.extend([[-selected, u_side, v_side], [-selected, -u_side, -v_side]])
            incidence[u, color].append(selected)
            incidence[v, color].append(selected)
            color_variables[edge, color] = selected
            palette.append(selected)
        formula.append(palette)
        formula.extend([[-x, -y] for x, y in combinations(palette, 2)])

    for incident in incidence.values():
        formula.extend(CardEnc.atmost(
            lits=incident, bound=2, vpool=variables, encoding=EncType.seqcounter,
        ).clauses)
        for selected in incident:
            formula.append([-selected] + [other for other in incident if other != selected])

    formula.append([color_variables[edges[0], 0]])
    for color in range(5):
        formula.append([-variables.id(("side", 0, color))])

    print(f"Searching order {order}, jumps {jumps}, {len(edges)} edges, "
          f"{formula.nv} variables and {len(formula.clauses)} clauses.", flush=True)
    with Solver(name=solver_name, bootstrap_with=formula.clauses) as solver:
        if not solver.solve():
            raise ValueError(f"No certified coloring found for {jumps}")
        model = set(solver.get_model())
        print(solver.accum_stats(), flush=True)

    certificate = []
    for color in range(5):
        neighbors = defaultdict(set)
        for edge in edges:
            if color_variables[edge, color] in model:
                u, v = edge
                neighbors[u].add(v)
                neighbors[v].add(u)
        assert all(len(adjacent) == 2 for adjacent in neighbors.values())
        remaining = set(neighbors)
        while remaining:
            start = min(remaining)
            cycle = [start]
            previous, vertex = start, min(neighbors[start])
            while vertex != start:
                cycle.append(vertex)
                previous, vertex = vertex, next(iter(neighbors[vertex] - {previous}))
            assert len(cycle) >= 4 and len(cycle) % 2 == 0
            remaining.difference_update(cycle)
            certificate.append({"color": color, "vertices": cycle})
    return certificate


order = int(sys.argv[1])
solver_name = sys.argv[2]
jumps = tuple(map(int, sys.argv[3:]))
certificate = find_decomposition(order, jumps, solver_name)
suffix = "-".join(map(str, jumps))
output = Path(f"order{order}-{suffix}.json")
output.write_text(json.dumps({"order": order, "jumps": jumps, "cycles": certificate}, indent=2) + "\n")
print(output, "cycle sizes", [len(cycle["vertices"]) for cycle in certificate], flush=True)
