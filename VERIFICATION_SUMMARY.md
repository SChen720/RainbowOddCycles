# Verification of the 30 November manuscript and formalization

The release candidate was built with Lean 4.36.0 on macOS ARM64. The project build directory started empty. The build reused only locked external dependency sources and their caches.

| Local check | Observed result |
|---|---|
| Mathematical source integrity | Reversible migration recovered all 17 original modules, including 209 named theorems and lemmas, from the verified mathematical revision. All nine dependency checkouts matched their pins before and after verification. |
| Independent statement and full build | `lake build Challenge` and `lake build` exited 0. The eight deliberate specification holes occur only in Challenge. |
| Axiom audit | `python3 verify.py` checked 945 project declarations and eight proved interface declarations. The transitive axiom union was `propext`, `Quot.sound`, `Classical.choice`. |
| Interface comparison | Separately exported Challenge and Solution matched at all nine targets using the pinned Lake comparator’s recursive `compareAt` and `checkAxioms` routines. |
| Solution replay | Lean's export checker, NanoDa and con-ron in verified mode exited 0. NanoDa reported no typechecker errors and one pretty-printer diagnostic while displaying axioms. |
| Metadata | The project metadata and CFF 1.2.0 citation passed their schema checks. |
| Manuscript | Two cached Tectonic builds from the distributed source, each in a fresh directory with `SOURCE_DATE_EPOCH=1795996800`, produced identical nine-page PDFs. The acknowledgment links to the public repository. The amsthm package issued its display-end proof-marker warning at line 396. |

The [local check record](verification/RELEASE_CHECKS.json) gives the digests and exit codes. The [Linux workflow](https://github.com/SChen720/RainbowOddCycles/actions/workflows/verify.yml) runs the default sandbox Comparator, independent kernels, and negative controls for each commit. Its hosted run is a separate verification record.
