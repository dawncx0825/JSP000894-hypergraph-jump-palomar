# Erdős 1075. A counterexample to a uniform hypergraph jump

The proposed assertion says that for each integer $r \ge 3$ there is a constant $c > 1/r^r$ with the following property. For every $\varepsilon > 0$ one can choose a function $m(n)$ tending to infinity such that for all sufficiently large $n$, every $r$-uniform hypergraph on $n$ vertices with at least
$$
(1+\varepsilon)(n/r)^r
$$
edges contains an induced subhypergraph on exactly $m(n)$ vertices with at least $c\,m(n)^r$ edges.

The theorem checked by Palomar, `StatementReview.solve1075`, negates the universal assertion above. Its statement leaves the failing uniformity unspecified. The [proof](Solution.lean#L10-L12) uses $r=5$ by applying the assumed assertion to that value and deriving a contradiction.

The cyclic template and potential are from the anonymous Zenodo archive (version 7, CC BY 4.0). The argument controls the oscillation of the potential and counts induced edges in disjoint slots. Counterexamples at multiples of a fixed order suffice for the eventual quantifier.

## Verification

[Question.lean](Question.lean) states the comparison target using only Mathlib. The statement has a deliberate proof hole. [Answer.lean](Answer.lean) proves `StatementReview.solve1075` via [Solution.lean](Solution.lean). The proof uses definitions from [Challenge.lean](Challenge.lean) and never imports Question. The [Comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Lean 4.35.0 and the committed Lake manifest, run

```sh
lake exe cache get
lake build Question Answer
lake env lean Answer.lean
```

## Sources and credit

- [Erdős problem 1075](https://www.erdosproblems.com/1075) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1075.lean). Statement material is adapted from The Formal Conjectures Authors under [Apache 2.0](LICENSE). We changed the module interfaces and restated the target for comparison.
- [Counterexamples to Erdős Problem 1075](https://doi.org/10.5281/zenodo.22667633) by Anonymous.
- [Related Lean development](https://doi.org/10.5281/zenodo.22667633). The archive includes earlier Lean code. Here the cyclic estimate, construction and counting proofs are reimplemented. The finite hypergraph definitions are adapted from FormalConjecturesForMathlib.

Xiru An directed the project. OpenAI Codex developed the rewritten Lean proofs, adapted the module interfaces and prepared the verification files. This repository contains a separate Lean implementation of a known mathematical argument. All claims about verification refer to the exact commit checked. See [formalization.yaml](formalization.yaml) for the provenance of the result.
