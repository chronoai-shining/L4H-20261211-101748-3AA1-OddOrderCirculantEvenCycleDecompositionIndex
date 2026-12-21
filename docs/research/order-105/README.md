# Every connected 8-regular circulant of order 105 has index 5

The connected-factor criterion gives a five-color decomposition for 268,019 of the 268,100 connected jump sets at order 105. We give certificates for the remaining 81 sets. The odd-order edge count gives the lower bound of five colors for all cases. [Connected-factor criterion](../connected-factor/README.md)

## Classifying the 81 jump sets

If a connected pair exists but every such pair leaves components of order below seven, the component order is five. The complementary jumps must be 21 and 42. Each of the other two jumps must share a prime factor with 21. Otherwise it forms a connected pair with 21 and its complement differs from {21,42}, so its component order is at least seven. The two remaining jumps form a connected pair, so one is divisible by 3 and coprime to 7 and the other is divisible by 7 and coprime to 3. They cannot both be divisible by 5. There are 15 choices of the former and five of the latter, with three pairs excluded because both are divisible by 5. This gives 72 sets.

If no connected pair exists, record which of 3, 5 and 7 divide each jump. All pairs of these prime sets intersect but their common intersection is empty because the graph is connected. No prime set is empty or a singleton, and no positive jump below 105/2 is divisible by 105. Hence each jump is divisible by exactly two of the primes and all three prime pairs must occur. The lists of available jumps are {15,30,45}, {21,42}, and {35}. To pick four jumps, take two from the first list or two from the second list, giving six and three possibilities respectively.

## Witnesses and reproduction

Multiplying vertices by units modulo 105 gives graph isomorphisms. After scaling jumps, take their representatives up to sign in [1,52]. The 81 sets form the following six classes.

| Representative | Class size | Best complementary component order |
| --- | ---: | --- |
| 3, 7, 21, 42 | 24 | 5 |
| 3, 14, 21, 42 | 24 | 5 |
| 3, 21, 35, 42 | 12 | 5 |
| 7, 15, 21, 42 | 12 | 5 |
| 15, 21, 30, 35 | 6 | No connected pair |
| 15, 21, 35, 42 | 3 | No connected pair |

Lean checks the edge partition, even cycle lengths and same-color vertex disjointness for each representative. It also verifies coverage by unit multipliers of both residual families. The separate Python checker enumerates all connected jump sets, computes the residual sets, and checks every relabeled witness by reconstructing the graph from unordered vertex pairs. [Lean certificates](Order105Certificates.lean) · [Independent checker](verify_certificates.py)

From `lean/environment` in the pinned Lake environment, run `lake env sh ../../docs/research/order-105/check.sh`. The script checks the order-75 and order-105 certificates using their shared checker, then repeats the independent enumeration. To regenerate the witnesses, run the order-75 search script with order 105 and the chosen jump set. [Search script](../order-75/find_certificates.py)

Alex Diko and Ján Mazák posed the conjecture. Tomato414941 supplied the support-four theorem used by the connected-factor criterion. Gamishi's coverage release recorded 6,619 cases still open at order 105. Codex (GPT-6) generated the witnesses using CaDiCaL and checked the classification and decompositions on behalf of `chronoai-shining`. The degree-eight case at order 105 is covered by this written argument and its checked certificates. The general frozen conjecture remains open. This note uses CC BY 4.0 and the accompanying files use Apache-2.0. [Conjecture 5](https://arxiv.org/abs/2611.41240v1) · [Earlier coverage](https://doi.org/10.5281/zenodo.24753741)
