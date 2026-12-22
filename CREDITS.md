# Problem 34 credits and reuse

This is a port of the [v1.1.0 proof](https://github.com/barislabs/math-research/tree/0545356616ba9d342d22ea55d9ad5499a58d7636/Problem34).
Baris Ari directed the project through BarisLabs and approved that earlier release.
OpenAI Codex agents developed the arguments, wrote the proofs and documentation
and performed the formal and independent agent checks. The port adds the Lean
module headers and export annotations, adjusts imports and proof steps for
Lean 4.36.0, and supplies standalone Challenge and Solution modules.
The [original credits](https://github.com/barislabs/math-research/blob/0545356616ba9d342d22ea55d9ad5499a58d7636/CREDITS.md)
describe the wider release. The following attribution and licence notes
are drawn from that release.

## Earlier work

- [Fleiner, Juhász, Kövér, Pach and Sándor](https://doi.org/10.1016/j.ejc.2026.104342)
  posed Problem 34. [Yang and Zhao](https://arxiv.org/abs/2608.11921) already
  refuted the general estimate for pairs. [Ford](https://arxiv.org/abs/math/0401223)
  and [Koukoulopoulos](https://arxiv.org/abs/0809.1072) obtained related exponents
  for multiplication tables.
  The [full classification](README.md) credits the stronger
  pair asymptotics and the prior Google DeepMind formalisation.

## Licences

Original Lean and Python code in the original release is available under the
[Apache License 2.0](LICENSE). Original explanatory text, research notes and papers
are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)
to the extent that the project controls the applicable rights. Attribute the
project as Baris Ari · BarisLabs, link the release and indicate changes.

These terms do not relicense third-party work or claim ownership of mathematical
facts. Lean, Mathlib and the other dependencies retain their own licences.
