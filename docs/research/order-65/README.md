# The order-65 case of the odd circulant conjecture

Every connected simple 8-regular circulant of order 65 has even cycle decomposition index 5. The proof covers all 35,945 connected jump sets, including the 40 listed as open at order 65 in gamishi's coverage table. The general upper bound in Conjecture 5 remains open.

## Proof

Write the jump set as four distinct integers in [1, 32]. A set of jumps generates a connected circulant on ℤ/65ℤ exactly when its gcd with 65 is 1. Edges from different positive jumps are distinct because the jumps lie strictly below half the order.

**Classify the jump sets.** A jump is a multiple of 5, a multiple of 13, or coprime to 65. The first two groups are disjoint, and the only available multiples of 13 are 13 and 26. If there are at most two multiples of 5, arrange the four jumps in a list with each of the three groups consecutive. Pair positions 1 and 3, and positions 2 and 4. Each nonunit group occupies at most two consecutive positions, so neither pair shares a prime divisor of 65. These pairs generate connected spanning 4-regular factors. The connected-pair theorem below applies with r = 2 and 65 > 16 and gives index 5. For all remaining connected cases, exactly three jumps are multiples of 5.

**Split the other cases into layers.** Write the jumps as a, b, c, d, where a, c, d are divisible by 5 and b is the remaining jump. The factor with jumps a and b is connected because gcd(65, a, b) = 1. The other factor, with jumps c and d, has five components, one per residue modulo 5. Each component is the connected circulant on ℤ/13ℤ with jumps c/5 and d/5, under the identification x ↦ t + 5x for a representative t of its residue. Both factors together partition the edges of the original circulant.

**Choose a designated square in each coloring.** The support-four theorem below gives a three-color even cycle decomposition of the spanning factor and of each of the five order-13 components. In each decomposition the designated color has support of size four. The cycles of that color are vertex-disjoint and have even length at least four, so the designated color consists of a single 4-cycle.

**Bound the intersection of the spanning square with any one layer.** If all four vertices of the spanning square lay in one residue class, the square would use only edges of jump ±a. These edges form a 13-cycle in that layer because a/5 is nonzero modulo 13, and a 13-cycle contains no 4-cycle. If exactly three vertices lay in a layer, the two neighbors of the fourth vertex in the square would both lie in that layer. They must use jump b or −b from the fourth vertex. They are distinct, so one uses b and the other uses −b. Their residues differ by 2b modulo 5, which is nonzero. Thus a layer meets the spanning square in at most two vertices.

**Translate and merge.** In each order-13 component translate the entire three-color decomposition by a shift in ℤ/13ℤ. A given vertex of its designated square can collide with a given vertex of the spanning square in that layer under exactly one shift. At most 4 × 2 = 8 of the 13 shifts are forbidden in each layer. After choosing an allowed shift independently in every layer, combine the six designated squares into one color. They are vertex-disjoint. Use two further colors for the spanning factor and two for the other factor, reusing the latter two across its disjoint components. Every edge belongs to exactly one cycle and same-color cycles are vertex-disjoint.

**Optimality.** Each color covers at most 64 edges, because the even lengths of its vertex-disjoint cycles sum to an even number no larger than 65. The graph has 65 × 8 / 2 = 260 edges, and four colors cover at most 256. Hence the index is 5.

## Reproduction

Use the topic's Lean 4.35.0 environment with Mathlib pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root, prepare the Lake environment and fetch its dependency cache if needed, then run the commands below. `Order65Families.lean` exhausts the jump classification using kernel reduction. `SquareLayers.lean` and `LayerPacking.lean` verify the square and translation lemmas abstractly. `LowerFromTarget.lean` checks the general lower bound in the admitted target's decomposition representation. The written proof applies the cited colorings and combines the witnesses.

```sh
cd lean/environment
lake update
lake exe cache get
lake env sh ../../docs/research/order-65/check.sh
```

The independent Python enumeration checks 15 disconnected sets, 35,425 connected-pair sets, and 520 layer cases. Among the layer cases, 40 have b equal to 13 or 26. It also checks 1,248 normalized ordered 4-cycles across the 156 choices of one multiple of 5 and one outside jump.

## Sources and credit

- Alex Diko and Ján Mazák posed Conjecture 5 and gave the general odd-order lower bound. [arXiv:2611.41240v1, Proposition 4 and Conjecture 5](https://arxiv.org/abs/2611.41240v1)
- The support-four and connected-pair Lean theorems are from tomato414941's TruthMines work. [Support-four theorem](https://github.com/tomato414941/truth-mines/blob/a6da4d15089ee86d5eafc97b70c9bf44f05a4351/TruthMines/CirculantEvenCycles/SingleSquareSupport.lean#L1420-L1437) · [Connected-pair theorem](https://github.com/tomato414941/truth-mines/blob/a6da4d15089ee86d5eafc97b70c9bf44f05a4351/TruthMines/CirculantEvenCycles/SingleSquareSupport.lean#L1441-L1461)
- gamishi recorded earlier coverage and the 40 remaining jump sets at order 65. [Fixed computation release](https://doi.org/10.5281/zenodo.24753741)
- Codex (GPT-6) prepared the order-65 argument, checked the companion Lean lemmas and ran the independent enumeration for the `chronoai-shining` contribution.

This written note is licensed CC BY 4.0. The companion code uses Apache-2.0.
