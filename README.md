# Rainbow quota thresholds for cycles joined at vertices or by paths

[中文说明](README.zh-CN.md) · [Research paper](PAPER.md) · [Theorem map](CLAIMS.md) · [Prior work](PRIORITY.md) · [Lean transcript](verification/check.txt)

For two fixed cycles sharing one vertex or joined by a path of fixed positive length, the rainbow avoidance threshold has the same order as for a triangle, $\sqrt{k^3/\ln k}$. Three triangles retain this order when they share a centre. Joining them in a chain at two distinct vertices gives a strictly smaller order.

Subsequent work gives matching bounds for [the three-triangle chain](https://github.com/QingCaiA/rainbow-cactus-chains) and treats additional cases of [bouquets at distance two](https://github.com/QingCaiA/rainbow-cycle-corridors).

Write $g(H,k)$ for the least $N$ such that for every $n\ge N$ and every ordered vector of $k$ nonnegative counts summing to $\binom n2$, there is an edge colouring of $K_n$ with exactly these counts and no rainbow $H$. Use infinity if necessary. Copies need not be induced. Their edges must have pairwise different colours across the entire copy. See [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2).

## Two cycles and larger families

Put $f(k)=\sqrt{k^3/\ln k}$. For each fixed cyclic target $H$ in the following families there is a positive integer $L_H$ such that, for all sufficiently large $k$,

$$
 f(k)/L_H<g(H,k)\le801f(k).
$$

| Family | Exact scope | Proof |
|---|---|---|
| Two cycles | Arbitrary lengths at least three. Distance zero identifies one vertex. Any positive distance uses a path with new internal vertices | [two_cycles](Rainbow/Positive.lean#L57) |
| Bouquet | Any fixed number of cycles with one common vertex, lengths chosen separately | [bouquet_order](Rainbow/Positive.lean#L36) |
| Bouquets at both ends of a path | Arbitrary multiplicities for length one or at least three. Length two is covered when one end carries a single cycle | [end_order and single_order](Rainbow/Positive.lean#L44) |
| Many centres | Replace each forest edge by a path of at least three edges. Attach arbitrary bouquets at original vertices | [garden_order](Rainbow/Positive.lean#L69) |
| Additional trees | In any of the above constructions, subsequently add isolated vertices and new leaves at arbitrary vertices | [pattern_order](Rainbow/Positive.lean#L15) |

The upper order was known. The new lower bound allows different cycle lengths, prescribed contacts and several centres. Prior work in this series already handles [cyclic pseudoforests](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) and [bouquets consisting entirely of triangles](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c).

## Three cycles give a separation

![The flower with centre 0 and the chain with cut vertices 2 and 4](cacti.svg)

Each graph has seven vertices and three triangles. The filled vertices belong to more than one triangle. The [flower](Rainbow/Seven.lean) has the known triangle order. For the [chain](Rainbow/ThreeChain.lean), every $k\ge28$ satisfies

$$
 g(\mathrm{Chain},k)<100k^{4/3}+1.
$$

For every real $M\ge0$, eventually $M g(\mathrm{Chain},k)<g(\mathrm{Flower},k)$. The [separation theorem](Rainbow/Results.lean#L65) compares the least thresholds directly.

The [general upper bound](Rainbow/Results.lean#L44) applies to graphs admitting no partition into two induced forests with crossing degree at most one on the first side. An [equal-packet construction](Rainbow/Bundle.lean) realizes all counts while giving each outside vertex one colour on all its edges into a reserved clique. On the lower-bound side, [root_choice](Rainbow/Roots.lean) supplies vertices supporting prescribed cycles after deletions. The [two-edge case](Rainbow/Twins.lean) can require moving an attachment point around a cycle.

This paper gives an upper bound for the three-triangle chain. The follow-up linked above establishes the matching order $(k^4/\ln k)^{1/3}$. We do not classify all cacti or all graphs of degeneracy two, optimize constants or prove uniform lower bounds for arbitrary growing targets. The [literature audit](PRIORITY.md) cannot certify global priority or first formalization. This work has not been peer reviewed.

## Reproduction

Use Git, Python 3.10 or later and [elan](https://github.com/leanprover/elan). The [Lean pin](lean-toolchain) selects Lean 4.19.0, commit `6caaee842e94`. The [manifest](lake-manifest.json) pins mathlib at [c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and fixes eight further packages. With a fresh checkout, fetch the packages and relevant mathlib cache.

~~~sh
git clone https://github.com/QingCaiA/rainbow-cactus-order.git
cd rainbow-cactus-order
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Data.Finset.Card Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Range Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Find Mathlib.Data.Nat.Log Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
python verify.py
~~~

If the pinned Lake package checkouts and build products are already available, use `python verify.py --packages PATH_TO_PACKAGES` from this repository. Add `--record` to write a new transcript. The archived check used this mode.

[verify.py](verify.py) checks versions and tracked dependency changes, compiles all 73 project modules serially into a fresh temporary directory and treats warnings as errors. [Audit.lean](Audit.lean) prints definitions, the signatures and axioms of 290 named public lemmas and theorems, and selected proof terms. It audits the transitive axioms of every project declaration, including private and generated ones. [Replay.lean](Replay.lean) replays project declarations in a fresh kernel environment containing only external imports. The pinned upstream build products are reused. See the [complete transcript](verification/check.txt) for hashes and results. The final line is `PASS all checks`.

The [recorded audit](verification/check.txt#L2571) finds only `propext`, `Quot.sound` and `Classical.choice`. [Kernel replay](verification/check.txt#L2650) checks 1,356 distinct declarations, including 1,052 theorem declarations. Three duplicate entries had identical theorem statements and proof terms. See [the two-cycle signature](verification/check.txt#L1239) and [the comparison of least thresholds](verification/check.txt#L1336).

For a separate illustration run `python demo.py`. It uses the finite hypotheses of `bundle_plan` directly, which allow much smaller examples than the asymptotic cutoff. The program enumerates every edge in twelve samples and checks the resulting histograms and the constant cross rows. [Example output](verification/examples.txt). No proof uses the demonstration.

Published by QingCaiA with OpenAI Codex contributions to research, formalization, verification and writing. Code MIT. Paper, diagram, explanatory text and reports CC BY 4.0. [Attribution and dependency notices](NOTICE.md).
