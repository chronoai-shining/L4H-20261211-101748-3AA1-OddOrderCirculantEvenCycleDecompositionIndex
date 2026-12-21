# Every connected 8-regular circulant of order 75 has index 5

The [connected-factor criterion](../connected-factor/README.md) leaves 50 jump sets at order 75. These fall into three classes under multiplication by units modulo 75. Lean checks a five-color decomposition for one representative of each class and verifies that the three classes cover all residual jump sets.

| Representative | Jump sets in its class | Number of cycles |
| --- | ---: | ---: |
| 3, 5, 15, 30 | 20 | 13 |
| 3, 10, 15, 30 | 20 | 13 |
| 3, 15, 25, 30 | 10 | 9 |

A connected circulant of order 75 has a connected two-jump factor because its order has only two prime divisors. Any complementary pair with component order at least seven gives a five-color decomposition by the connected-factor criterion. The only smaller possible component order is five, for which the complementary jumps must be 15 and 30. If another jump is a unit, pair it with 15 to obtain a connected factor whose complement has larger components. Hence the residual sets contain 15 and 30, one jump divisible by 3 and coprime to 5, and one divisible by 5 and coprime to 3. Both 15 and 30 are divisible by 3 and 5, so the two exclusive jumps form the only connected pair. There are 10 choices of the former exclusive jump and five choices of the latter.

A unit multiplier is a graph isomorphism after replacing each scaled jump with its positive representative below 75/2. Thus the three certified witnesses cover all 50 residual sets. The odd-order edge bound gives the lower bound of five colors in every case.

Lean checks that each listed cycle has even length at least four, that vertices are distinct in the combined cycles of each color, and that the cycle edges form a permutation of the circulant edge list. The sorted lists are used only to compare edge multisets. The separate Python checker reconstructs the graph by testing every unordered vertex pair, then verifies the relabeled witnesses. [Lean certificates](Order75Certificates.lean) · [Independent checker](verify_certificates.py)

Run `lake env lean --trust=0 ../../docs/research/order-75/Order75Certificates.lean` from `lean/environment` with the pinned Lake environment set up. Run `python3 docs/research/order-75/verify_certificates.py` from the repository root. The certificates were found using CaDiCaL through `python-sat==1.8.dev25`. The search script takes the order, solver name, and four jumps as arguments. Lean and the independent checker work directly from the recorded witnesses.

Alex Diko and Ján Mazák posed Conjecture 5. The connected-factor argument uses tomato414941's support-four theorem. Gamishi's coverage release recorded the earlier remaining cases. Codex (GPT-6) generated and checked the three witnesses on behalf of `chronoai-shining`. This note uses CC BY 4.0 and the accompanying files use Apache-2.0. [Conjecture 5](https://arxiv.org/abs/2611.41240v1) · [Earlier coverage](https://doi.org/10.5281/zenodo.24753741)
