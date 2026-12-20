# Irrationality of reciprocal sums at integral rates of degree at least four

**Xuxu Research Lab (續續研究室)** · Lean 4.37.1 port · v0.4.0

[Paper](paper/higher-rates.pdf) · [LaTeX](paper/higher-rates.tex) · [Verification report](verification/README.md) · [Original Lean proof, v0.3.0](https://github.com/113121101/erdos-243-higher-rates/releases/tag/v0.3.0) · [Challenge](Challenge.lean) · [Proof](Solution.lean) · [Credits](NOTICE)

## Mathematical statement

Fix a natural number $d\ge4$. Let $a:\mathbb N\to\mathbb N$ be strictly increasing. Assume

$$
\lim_{n\to\infty}n^d\left(\frac{a_n^2}{a_{n+1}}-\left(1+\frac{d}{n}\right)\right)=0.
$$

Then $\sum_{n=1}^{\infty}1/a_n$ converges and its sum is irrational. This proves a family of cases of [Erdős problem 243](https://www.erdosproblems.com/243). The remainder assumption is essential to the scope of this proof. The unrestricted question is outside its scope.

The same public statement appears in both modules as `Xuxu243.higher_integral_rate`. The limit uses $n$, and the summand uses $n+1$ because Lean indexes the series from zero. A positive sequence indexed from one can be extended by setting $a_0=0$. The value of the expression at zero has no effect on the limit.

## Structure of the proof

* [TailTheory.lean](TailTheory.lean) adapts Will Cook's reduction from rationality to a constrained polynomial recurrence, including its modular square condition. See [NOTICE](NOTICE) for the exact upstream revision.
* [Solution.lean](Solution.lean) derives the parameter bound $m\le2d^3$ using a real obstruction, applies the arithmetic contradiction and handles the initial index.
* [Arithmetic.lean](Arithmetic.lean) proves the contradiction for all $d\ge4$. The proof uses finite modular certificates for degrees 4–48, prime intervals for 49–12001 and binomial carries for all degrees from 12002. The last interval certificate extends to 15769 and overlaps the infinite argument.
* [Challenge.lean](Challenge.lean) contains the target with one deliberate placeholder for Comparator. The proof modules never import it. The conclusion includes both summability and irrationality.

## Reproduction

Install Lean with Elan. Keep the supplied toolchain and Lake manifest. From this directory run

```sh
lean --version
lake exe cache get
lake build TailTheory
lake build Arithmetic
lake build Challenge Solution
python reproduce.py
python crosscheck.py
```

The optional Python checks use only the standard library (Python 3.10 or later, assertions enabled). The generator compares the certificate text with the Lean file. The independent checker recomputes the arithmetic from the interval data. Neither script runs during the Lean proof.

For a local kernel dependency check create a separate file with the following contents and run `lake env lean Audit.lean`.

```lean
import Solution
#print axioms Rates.impossible
#print axioms Rates.higher
#print axioms Xuxu243.higher_integral_rate
#check Xuxu243.higher_integral_rate
```

For sandboxed comparison use `lake comparator` on a separate clean checkout on Linux with bubblewrap and the dependencies described in `lake help comparator`. Local tests alone do not constitute [Palomar verification](https://github.com/PalomarRegistry/PalomarSubmission).

## Provenance and status

The target is Theorem 1 of the linked preprint. Its formulation uses real division and the natural-number version of the exponent. The public statement spells out the limit in place of the earlier `Rates.Rate` definition. Comparator is configured to allow only `propext`, `Classical.choice` and `Quot.sound`.

The question comes from Erdős and Graham. The quadratic case listed in [the paper](paper/higher-rates.pdf) supplies context only. The adapted Cook argument supplies the analytic reduction. The higher-degree parameter bound, the degree split and the contradiction in this development come from the v0.3.0 project. This port reorganizes that proof into Lean modules and updates imports, induction branch names, conversions and Mathlib lemmas. It introduces an explicit target without project-specific definitions.

A human directed the research experiments, selected the result and requested the port. OpenAI models developed the argument, implementation and documentation. No independent human mathematical review is claimed.


The [paper](paper/higher-rates.pdf) is unchanged from v0.3.0 and refers to the original Lean 4.29.1 project. The byte-identical original source is retained as [archival text](legacy/Erdos243Higher.lean.txt) outside the 4.37.1 build. For its dependencies use the [v0.3.0 tag](https://github.com/113121101/erdos-243-higher-rates/tree/v0.3.0).

## Verification and licensing

The local [Comparator report](verification/comparator.json) records acceptance. The Lean kernel, con-ron and NanoDa all accepted the solution export on Windows. This run had no Linux sandbox. No official Palomar review or registration is claimed.

Code © 2026 Xuxu Research Lab and contributors under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for upstream attribution. Paper and LaTeX © 2026 Xuxu Research Lab under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [CITATION.cff](CITATION.cff) for the software citation.
