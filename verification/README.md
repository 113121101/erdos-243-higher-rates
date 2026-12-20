# Local verification of the 4.37.1 port

**Result — accepted by Lean Comparator, con-ron and NanoDa.** This local Windows run used the Xuxu Research Lab source files in this release. No Palomar review or registration has taken place.

| Check | Evidence |
| --- | --- |
| Statement equality, allowed axioms and Lean default kernel | [Raw Comparator JSON](comparator.json) |
| Second kernel | [con-ron accepted 69,139 declarations](con-ron.txt) with `--jobs=2 --verified` |
| Advisory kernel | [NanoDa exit status and hashes](kernels.json) |
| Axioms of three theorems | [Input](Audit.lean.txt) and [output](axioms.txt) |
| Finite arithmetic | [Independent check](crosscheck.txt) and [generator output](../certificates.txt) |

## What the run covered

The Lean toolchain was 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`) on Windows x86-64. All nine dependency revisions matched [the manifest](../lake-manifest.json), including Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.

The proof modules were compiled directly in dependency order against a local Mathlib cache. The [challenge](../Challenge.lean) was compiled separately under a generated module name. The proof imports neither the challenge nor its placeholder. The [source configuration](../comparator.json) names one theorem. The generated configuration in the raw report has a different challenge module name because of this separation.

The local driver used the protected configuration and export target routines from [PalomarSubmission at c18d9ea](https://github.com/PalomarRegistry/PalomarSubmission/tree/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92), then ran the Lean distribution's `leanexport` with [these targets](export-targets.json). Comparator read the two existing exports. Its build and export stages therefore say `skipped`. The statement comparison, axiom check and Lean kernel replay each say `success`. The same solution export was replayed separately by con-ron and NanoDa. NanoDa used two threads, natural number and string extensions, and the same permitted axioms. Its output was empty and its exit code was zero. [Run summary](kernels.json) records the actual export hashes. Independently generated files may differ, including because of the random challenge module name.

The Windows run used `--inadvisably-no-sandbox` on the project's own exports. The raw report states `sandboxed: false`. It did not exercise Palomar's isolated Linux build, repository authentication, full dependency audit, submission metadata checks for acceptance, or editorial review. The theorem is a conditional result for integral rates of degree at least four. These checks do not establish priority or settle the full Erdős problem.

## Recheck

See the [build instructions](../README.md#reproduction). For a fresh sandboxed comparison use a clean checkout on a Linux host that meets the requirements in `lake help comparator`. The source manifest for this release is [SHA256SUMS](../SHA256SUMS).
