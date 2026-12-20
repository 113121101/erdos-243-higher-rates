# Irrationality of reciprocal sums at integral rates of degree at least four

**Xuxu Research Lab (續續研究室)** · Preprint · v0.3.0 · 20 December 2026

[Read the paper (8 pages)](paper/higher-rates.pdf) · [LaTeX source](paper/higher-rates.tex) · [Lean proof](Erdos243Higher.lean#L6602) · [Verification record](verification.txt)

## The result

Let $d \ge 4$ be any fixed integer. For every strictly increasing sequence of positive integers indexed from 1, assume

$$
\lim_{n\to\infty} n^d\left(\frac{a_n^2}{a_{n+1}}-1-\frac{d}{n}\right)=0.
$$

Then the sum of the reciprocals converges and is irrational. The degree has no upper bound. This is a special case of [Erdős problem 243](https://www.erdosproblems.com/243). The theorem requires the stated remainder. The general problem remains outside its scope.

Cook's reduction gives a polynomial recurrence. Our argument bounds its integer parameter by examining two real points, then forces each prime in $(2d/3,d-2]$ to divide the parameter. The proof splits into three ranges.

| Degree | Method | Lean declaration |
| --- | --- | --- |
| 4–48 | One- and two-step modular tests | [Rates.small](Erdos243Higher.lean#L6011) |
| 49–12001 | Four primes on each of 21 intervals | [Rates.medium](Erdos243Higher.lean#L6292) |
| 12002 and above | Comparison of binomial carries | [Rates.large](Erdos243Higher.lean#L5079) |

[Rates.Rate](Erdos243Higher.lean#L6529) uses the original index in the limit. [Rates.higher](Erdos243Higher.lean#L6602) sums from the first positive index, using a strictly increasing map on the natural numbers. Set $a_0=0$ to extend a sequence in the paper. The manuscript gives sources for the earlier cubic, nonintegral and quadratic results.

## Check the proof

Use Elan, the supplied Lean 4.29.1 toolchain and the pinned Mathlib v4.29.1 manifest. From the repository root run

```sh
lake exe cache get
lake env lean -j3 -s65536 -o Erdos243Higher.olean Erdos243Higher.lean
```

The first setup may download dependencies and build artifacts. The recorded check ran Lean directly with installed Mathlib and dependency libraries on `LEAN_PATH`. It did not require a precompiled project module. The [build log](lean.log) includes 36 linter warnings in upstream material. Check the exit status and the final axiom report

```text
'Rates.higher' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lean checks the finite witnesses internally. No Python execution, placeholders, additional axioms or external solver are required.

## Recompute the tables

Both optional scripts use Python 3.10+ and its standard library. Run with assertions enabled.

```sh
python -B crosscheck.py
python -B reproduce.py
```

* [crosscheck.py](crosscheck.py) starts from the two displayed tables. Pascal addition and a fresh search for modular obstructions check all 5,531,760 signed candidates, with 2,162 after divisibility and zero at the end. It also checks each interval and product in Table 1. It never reads the Lean file or the generator.
* [reproduce.py](reproduce.py) regenerates the finite sections and checks the resulting text against the Lean file. [certificates.txt](certificates.txt) records the expected output.

To rebuild the manuscript run `tectonic higher-rates.tex` inside `paper/`. [SHA256SUMS](SHA256SUMS) covers the distributed bytes of the files. Rebuilt PDF metadata can differ.

## Credits, licensing and verification

The project lead directed the investigation and requested generalisation and verification. OpenAI models developed the mathematical argument, wrote the Lean and Python code, ran the checks, searched the literature and drafted the manuscript. The preprint has not been peer reviewed. No claim of global priority is made.

* **Paper and LaTeX** © 2026 Xuxu Research Lab, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
* **Lean and Python code** [Apache License 2.0](LICENSES/Apache-2.0.txt). See [NOTICE](NOTICE) for changes to Will Cook’s sources and two Mathlib congruences.
* **Verification** The Lean source and build record retain their review-stage headers to keep the verified files byte-identical. A fresh project build against the pinned local Mathlib cache reproduced the included log after line-ending normalisation.

See [CITATION.cff](CITATION.cff) for the companion software citation.
