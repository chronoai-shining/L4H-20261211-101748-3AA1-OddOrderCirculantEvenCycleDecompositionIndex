# Packing squares in two circulant subgraphs

Every connected simple 8-regular circulant of order `pqr`, with `p`, `q`, and `r` distinct odd primes, has even cycle decomposition index 5. The argument packs one designated square in each component of two spanning 4-regular subgraphs. [Diko and Mazák, Conjecture 5](https://arxiv.org/abs/2611.41240v1)

## Two packing criteria

Partition the jumps into pairs `A` and `B`. Let `gA` and `gB` be the gcd of each pair with the order `n`. Each factor’s components are the residue classes modulo its gcd. Relabel so `gA ≤ gB`. Connectivity gives `gcd(gA,gB) = 1`. A component is a connected odd 4-regular circulant, so it has a three-color even cycle decomposition with one color consisting of a single square. [Support-four theorem](https://github.com/tomato414941/truth-mines/blob/a6da4d15089ee86d5eafc97b70c9bf44f05a4351/TruthMines/CirculantEvenCycles/SingleSquareSupport.lean#L1420-L1437)

**Component order at least 17.** In the `A`-component of residue zero, take a designated square `Q` and its decomposition. Translate the decomposition by `0,…,gA−1`, one shift into each `A`-component. For each vertex of `Q`, its translates have distinct residues modulo `gB` because `gA ≤ gB`. Each `B`-component meets the union of the designated `A`-squares in at most four vertices. At most 16 translations of a designated `B`-square inside its component meet those vertices. If `n/gB ≥ 17`, a translation avoiding them exists. [Lean check of the four-vertex bound](TranslatedSquares.lean) · [Translation avoidance lemma](../order-65/LayerPacking.lean)

**One jump divisible by `gB`.** Suppose `gB` is prime, `gB ≥ 2gA+1`, `gB ≥ 5`, and exactly one `A`-jump vanishes modulo `gB`. Let `v` be the nonzero residue of the other jump. A simple square in `A` uses both jumps because a single-jump component is an odd cycle. Its projected nonzero steps are `+v` and `−v`, in equal numbers because their signed coefficient sum has absolute value at most four and is divisible by `gB`. Exactly two steps are nonzero, and they cannot be adjacent because opposite steps of the same jump would revisit a vertex. The square thus projects to two vertices at each of two residues `x` and `x+v`.

For each `i` from 0 to `gA−1`, use the Chinese remainder theorem to choose a translation with residues `i` modulo `gA` and `2iv` modulo `gB`. The translated square projects to the residues `x+2iv` and `x+(2i+1)v`. All `2gA` residues are distinct, since `v` is invertible modulo `gB` and `2gA < gB`. Each `B`-component meets the squares in at most two vertices. If `n/gB ≥ 9`, at least one shift of its designated square avoids both.

In either case merge the designated-square colors from the factors. The designated squares are vertex-disjoint across factors and within each factor. Use four further colors, two per factor, to give a five-color decomposition. Four colors cover at most `4(n−1)` edges, since one color uses at most `n−1` vertices when `n` is odd and the cycle lengths are even. The graph has `4n` edges.

## Three distinct odd primes

If a connected pair leaves complementary component order at least seven, the connected-factor criterion applies. Every connected pair outside that criterion leaves the unique order-five pair `n/5, 2n/5`. [Connected-factor criterion](../connected-factor)

Suppose there is a connected pair with jumps `c,d` outside the order-five pair. Write `n/5 = st` with distinct primes `s,t`. Both `c` and `d` must share a prime divisor with `st`, since a connected mixed pair would leave a different complement. They share no common prime divisor of `n`. Thus one is divisible by `s` and the other by `t`, each coprime to the opposite prime. Split the jumps into mixed pairs. Their gcds are `s,t`. In the factor with smaller gcd, one jump is divisible by the larger prime and one is coprime to it.

If there is no connected pair, take the sets of prime divisors of the four jumps among the three primes of `n`. They intersect pairwise and have empty total intersection. None is a singleton, since every other set would then contain its prime. None contains all three primes, since each jump is positive and below `n`. All three two-element sets must therefore occur and one occurs twice. Pair each copy of the repeated type with a different type. The two gcds are the two primes of the repeated type. In the factor with smaller gcd, one jump is divisible by the larger prime and one is coprime to it.

Both constructions give distinct primes `gA < gB`. The number `n/gB` is the product of two distinct odd primes, so it is either at least 17 or equals 15. The first packing criterion covers the former. In the latter case `n = 15gB` and `gB ≥ 7`. In the mixed-pair construction the two gcds are the primes of `n/5`, so `gA = 3`. In the repeated-type construction the type `{5,gB}` cannot repeat, since only one jump below `n/2` is divisible by `5gB = n/3`. Hence `gA = 3` there as well. The second criterion applies because `gB ≥ 2gA+1`.

Lean 4.35.0 verified the four-vertex bound at trust zero with warnings as errors. The exact enumeration in `verify-coverage.py` confirms that the three criteria cover every connected jump set at orders 105, 165, 195, and 231. The argument above covers all orders that are products of three distinct odd primes.

Codex (GPT-6) developed the two packing criteria and checked the counting bound on behalf of `chronoai-shining`. The component colorings use the cited support-four theorem. This note uses CC BY 4.0 and the companion code uses Apache-2.0.
