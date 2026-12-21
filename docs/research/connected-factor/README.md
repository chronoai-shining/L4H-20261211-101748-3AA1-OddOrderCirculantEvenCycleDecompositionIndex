# Connected factors with component order at least seven

Let Cₙ(a,b,c,d) be a simple 8-regular circulant of odd order n > 16. If gcd(n,a,b) = 1 and n/gcd(n,c,d) ≥ 7, its even cycle decomposition index is 5. In particular, every connected 8-regular circulant whose odd order exceeds 16 and is a prime power or a product of two primes has index 5.

## Proof

Set g = gcd(n,c,d) and m = n/g. The factor with jumps a,b is connected. The factor with jumps c,d splits into g residue classes modulo g. Each component has order m and is the connected circulant with jumps c/g,d/g, since their gcd with m is one. The two factors partition the edges. Use the support-four theorem for a three-color even cycle decomposition of the spanning factor. The designated color consists of a 4-cycle Q. [TruthMines, support-four theorem](https://github.com/tomato414941/truth-mines/blob/a6da4d15089ee86d5eafc97b70c9bf44f05a4351/TruthMines/CirculantEvenCycles/SingleSquareSupport.lean#L1420-L1437)

If g = 1, both factors are connected. Apply the connected-pair theorem with r = 2 and n > 16. [TruthMines, connected-pair theorem](https://github.com/tomato414941/truth-mines/blob/a6da4d15089ee86d5eafc97b70c9bf44f05a4351/TruthMines/CirculantEvenCycles/SingleSquareSupport.lean#L1441-L1461)

Now take g > 1. At most one of a,b is divisible by g, since they generate the spanning factor. Any three vertices of a 4-cycle include two consecutive vertices, so if neither jump is divisible by g, no layer meets Q in three vertices. If exactly one jump is divisible by g, call it a. Four vertices in one layer would form a simple 4-cycle using only ±a. Every component of the graph using only ±a is an odd cycle, because a has odd additive order. If exactly three vertices lie in a layer, the fourth vertex has two neighbors in that layer, one a step +b away and one a step −b away. Their residues differ by 2b modulo g, which is nonzero because g is odd and b is nonzero modulo g. Thus Q meets each layer in at most two vertices. [Supporting square lemma](../order-65/SquareLayers.lean)

For m ≥ 9, the support-four theorem gives a three-color decomposition of the component with a designated 4-cycle. A translation can avoid the at most two vertices of Q in that layer, since at most eight translations cause a collision. For m = 7, the component is the complement of a 7-cycle. The nonzero residues modulo 7 have three classes up to sign, and the component uses two of them. Scale by the inverse of the omitted step so that the component has jumps 2,3. To avoid any two vertices, translate one to 0 and reflect if needed so the other is t ∈ {1,2,3}. If the layer has fewer forbidden vertices, enlarge the forbidden set to any pair. The table gives one even cycle per color, with the designated square avoiding 0,t. Lean checks that the cycles partition the edges in each row. [Translation lemma](../order-65/LayerPacking.lean) · [Lean certificates](LayerSeven.lean)

| t | Designated square | Other square | Hexagon |
| --- | --- | --- | --- |
| 1 | (2,5,3,6) | (0,3,1,4) | (0,2,4,6,1,5) |
| 2 | (1,3,6,4) | (0,2,5,3) | (0,4,2,6,1,5) |
| 3 | (1,4,2,5) | (0,2,6,3) | (0,4,6,1,3,5) |

Take the union of the designated squares as one color. Within the spanning factor use two additional colors. Within the complement use two further colors, reusing those colors across disjoint components. This gives five colors. Every 8-regular graph of odd order n has 4n edges, and four colors cover at most 4(n−1) edges because the total even cycle length of a color is even and no larger than n. Thus five colors are necessary.

## Consequences

If n has at most two distinct prime divisors, connectivity supplies a connected pair. With one prime divisor, choose a jump coprime to n and any other jump. With two prime divisors, choose one jump outside the multiples of each prime. If one jump serves both purposes, pair it with any other jump.

The only possible complementary component order below seven is five. A complementary pair requires two distinct positive jumps below n/2 divisible by its gcd with n, so orders one and three cannot occur. The order-five pair must be precisely n/5, 2n/5. For a power of five there is a unit jump. Pair it with one of these two jumps and the complementary pair cannot be the order-five pair. For a prime power with a different prime divisor, five is impossible. If n = 5q for a distinct prime q, connectivity gives a jump outside the multiples of q. Pair that jump with q = n/5. The pair is connected since q is coprime to 5, and the complementary pair is different from the order-five pair. For products of two primes neither of which is five, component order five is impossible.

The finite jump-set audit covers the orders listed below. The last column counts connected jump sets for which every connected pair leaves components of order five, or for which no connected pair exists. Each zero establishes the index of every connected graph of that order by the criterion. Positive entries count the cases outside this criterion. Some of those cases may have independent proofs. [Audit script](verify-coverage.py) · [Prior coverage](https://doi.org/10.5281/zenodo.24753741)

| Order | Connected jump sets | Outside the criterion |
| --- | ---: | ---: |
| 65 | 35,945 | 0 |
| 69 | 46,046 | 0 |
| 75 | 65,515 | 50 |
| 77 | 73,810 | 0 |
| 81 | 90,675 | 0 |
| 85 | 111,860 | 0 |
| 87 | 122,409 | 0 |
| 91 | 148,980 | 0 |
| 95 | 178,239 | 0 |
| 99 | 210,055 | 0 |
| 105 | 268,100 | 81 |

At order 75, the 50 cases outside the criterion have jumps 15,30, one jump divisible by 3 and coprime to 5, and one divisible by 5 and coprime to 3. At order 105, 72 cases have a connected pair with complementary order five only, and nine have no connected pair.

To reproduce the certificates with the topic environment set up, run `lake env lean --trust=0 ../../docs/research/connected-factor/LayerSeven.lean` from `lean/environment`. Run `python3 docs/research/connected-factor/verify-coverage.py` from the repository root to repeat the jump-set audit. The general assembly of the cycle decompositions is the written argument above.

Alex Diko and Ján Mazák posed the conjecture. TruthMines supplies the support-four theorem. Gamishi's coverage records the earlier open counts. Codex (GPT-6) prepared the criterion and checked the three order-seven witnesses and the finite coverage on behalf of `chronoai-shining`. This note uses CC BY 4.0 and the companion code uses Apache-2.0. [Diko and Mazák, Conjecture 5](https://arxiv.org/abs/2611.41240v1) · [Coverage release](https://doi.org/10.5281/zenodo.24753741)
