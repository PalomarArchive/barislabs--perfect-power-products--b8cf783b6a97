# Deleting integers to avoid perfect-power products

How many integers must we delete from 1 through $n$ to prevent a product of
$k$ remaining factors from being a perfect $d$th power? For fixed integers
$1 < k < d$, Problem 34 asks whether the **minimum** number of deletions
has order $n^{k/d}$.

**Only two factors and cubes have this order of growth.** The conclusion holds
both when the factors must be distinct and when they may repeat. This is a
standalone port of the [BarisLabs v1.1.0 proof](https://github.com/barislabs/math-research/tree/0545356616ba9d342d22ea55d9ad5499a58d7636/problem-34).
It contains the mathematical development as well as the comparison interface.

## Read the statement first

For cubes, keeping both 2 and 4 lets us make 8, so at least one must go.
For fourth powers, keeping 4 alone permits 4 × 4 = 16 under the repeated rule.
The first example constrains both rules. The second only constrains the repeated rule.

[Challenge.lean](Challenge.lean) defines both deletion counts without importing
the solution. Its only three proof holes mark the statements to compare.
[Solution.lean](Solution.lean) imports the actual proofs from
[Complete.lean](Problem34/Complete.lean).

Write $q=d-k$ and set

$$A(k,q)=\min_{0<y\le 1} y^{-q/k}(1+y+\dots+y^q).$$

1. `problem34_limit_classification` divides either deletion count by $n^{k/d}$.
   If $A<2$ the ratio tends to zero. If $A>2$ it tends to infinity. Equality
   occurs exactly at $(k,d)=(2,3)$, where both ratios tend to the same positive
   finite constant. The statement defines the threshold by an infimum.
   [ThresholdBasic.lean](Problem34/ThresholdBasic.lean) proves attainment.
2. `problem34_theta_iff` gives the two-sided estimate for either rule separately.
3. `problem34_published_iff` gives the full chain of inequalities in
   [Problem 34](https://doi.org/10.1016/j.ejc.2026.104342), numbered 28 in the preprint.

For example $k=3,d=4$ gives $A\le 3\sqrt[3]{2}/2<2$ by taking $y=1/2$.
Here the proposed lower bound fails. For $k=2,d=4$ the expression is
$1/y+1+y\ge 3$, so the proposed upper bound fails instead.

[Base.lean](Problem34/Base.lean) proves the equivalence with the original
maximum-size formulation by taking complements. A tuple of fewer than $d$
factors cannot be a union of groups of $d$ equal entries. The limits hold for
fixed parameters along all integer cutoffs. They make no uniform assertion
when the parameters vary with the cutoff.

## Reproduce

Use Lean 4.36.0 with the committed Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the project root run

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

The last command is the standard Linux comparison with Bubblewrap.
For a direct axiom check, put the following in a separate Lean file and
run `lake env lean` on it.

```lean
import Solution
#print axioms Problem34.problem34_limit_classification
#print axioms Problem34.problem34_theta_iff
#print axioms Problem34.problem34_published_iff
```

The [configuration](comparator.json) permits only propositional extensionality,
classical choice and the soundness of quotient types. The three intentional
Challenge holes do not appear in the solution.

## Earlier work and authorship

[Yang and Zhao](https://arxiv.org/abs/2608.11921) had already disproved the
general proposal. Their two-factor asymptotics are stronger than the limits
needed here for $d\ge4$. [Google DeepMind](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2608.11921)
previously formalised those pair results. This project proves its pair inputs
internally. See [credits](CREDITS.md) and [metadata](formalization.yaml).

**Baris Ari · BarisLabs** directed the project and chose the verification goals
as part of research into guiding and checking AI agents. OpenAI Codex agents
researched the literature, developed the mathematics, wrote the Lean code and
documentation, ported the proof and ran the checks. Separate AI agents reviewed
the original release and this port. No claim of priority, human mathematical review or
endorsement by the authors of the cited work is made.

