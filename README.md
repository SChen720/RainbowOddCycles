# Rainbow odd cycles of prescribed lengths

This project proves both exact colour-degree threshold formulas in Theorem 1.1 of *Vertex-disjoint rainbow odd cycles of prescribed lengths* in Lean 4. The combined statement is `PrescribedRainbowCycles.Extremal.exact_thresholds` in [ExactThresholds.lean](PrescribedRainbowCycles/ExactThresholds.lean). Read the [paper (PDF)](paper/manuscript.pdf) or the [LaTeX source](paper/manuscript.tex). See the [manuscript correspondence](THEOREM_ALIGNMENT.md) for the definitions and the version used.

**Mathematical results:** Shuyan Chen and Luyi Li. **Lean formalization and maintainer:** Shuyan Chen. Codex assisted with proof development and verification. [Attribution](ATTRIBUTION.md) · [Citation](CITATION.cff) · [Code license](LICENSE) · [Manuscript copyright](paper/COPYRIGHT.md) · [中文说明](README_zh.md)

## Main results

For any fixed nonempty list of odd lengths $\ell_1,\ldots,\ell_k\ge3$, $k\ge1$, and all sufficiently large $n$,

$$
f_{\boldsymbol\ell}(n)=\left\lceil\frac{n+k}{2}\right\rceil,
\qquad g_{\boldsymbol\ell}(n)=\left\lfloor\frac n2\right\rfloor+k.
$$

The graph is a finite simple undirected graph with arbitrary edge-colouring; proper colouring is not assumed. Both functions are least **integer** minimum colour-degree forcing thresholds. For $f$, the prescribed cycles are individually rainbow and pairwise vertex-disjoint. For $g$, their edge union is also rainbow. Repeated prescribed lengths are allowed.

The original main declarations `PrescribedRainbowCycles.Extremal.f_exact`, `g_exact` and `exact_thresholds` are in [ExactThresholds.lean](PrescribedRainbowCycles/ExactThresholds.lean). The development also proves all five intermediate goals, sharpness constructions and integer minimality. It does not claim every cited theorem, optimal explicit order bounds, the full real-valued defect API, or extensions to $k=0$ or $n=0$.

## Independent interface and proof modules

[Challenge.lean](Challenge.lean) imports Mathlib only and independently states the objects and goals. Its eight `sorry` bodies are explicit statement placeholders, not completed proofs. There are no definition holes. [Solution.lean](Solution.lean) imports the proof of the exact thresholds, never Challenge, and contains eight proved wrappers. The ninth Comparator target, `PrescribedRainbowCycles.Extremal.forcing_exists`, has a complete proof in each environment. Only `propext`, `Quot.sound` and `Classical.choice` are permitted.

| Modules in `PrescribedRainbowCycles/` | Mathematical role |
|---|---|
| `Basic`, `UnformalizedTargets` | Graphs, colours, cycles, packings, sharpness and five goal interfaces |
| `FiniteSunflower`, `RainbowMatching` | Sunflowers and rainbow matchings |
| `TriangleStability`, `TrianglePacking`, `GlobalTrianglePacking` | Triangle stability and packings |
| `RainbowPaths`, `RainbowAverage`, `RainbowCMNO` | Paths, averaging and degree estimates |
| `TrianglePaths`, `SeedPaths`, `BoundedDefect` | Extensions and the bounded-defect bridge |
| `UpperBounds`, `ComponentwiseTriangles`, `ExactThresholds` | Upper bounds, minimality and exact thresholds |
| `ManuscriptRefinements` | Explicit sunflower bound, endpoint counts, edge-minimal core and triangle restoration, replacement losses |

The source audit recovers each of the 17 original proof modules byte for byte after reversing import path and documentation changes. All five goals in `UnformalizedTargets` have proofs. [Theorem alignment](THEOREM_ALIGNMENT.md)

## Build and verify

Pinned versions: Lean **4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib **`cedb8afa01aa10d8483a3740b748a59502bb8c7e`**. All nine dependencies are public and locked. Install Lean through elan and Python 3.9 or later, then run at this project root:

```sh
export MATHLIB_NO_CACHE_ON_UPDATE=1
python3 scripts/check-sources.py
python3 scripts/fetch-mathlib-cache.py
python3 scripts/check-locked-dependencies.py
lake build Challenge
lake build
python3 verify.py
```

For a clean project build remove only `.lake/build` before the build commands. Do not run `lake update`. `verify.py` audits 945 project declarations plus eight wrappers, including their transitive axioms and all five original goals. `verification/baseline/*.lean.txt` contains required mathematical source snapshots for the inverse-migration check; these are data, not imported modules. No private path, file or repository is needed to build.

## Comparator and independent kernels

Use x86_64 Ubuntu/Linux with Python 3.11 or later to check the statement interface and replay proof terms. Install prerequisites and the official pinned bubblewrap:

```sh
sudo apt-get update
sudo apt-get install -y git curl meson ninja-build pkg-config libcap-dev python3-jsonschema python3-yaml
python3 scripts/fetch-policy.py
bash .lake/palomar-policy/scripts/install_bwrap.sh /tmp/palomar-tools
export PATH="$(lean --print-prefix)/bin:/tmp/palomar-tools:$PATH"
bash scripts/verify-comparator.sh
python3 scripts/verify-independent.py
python3 scripts/comparator-controls.py
```

Comparator checks the nine configured targets in its default sandbox. Independent replays use Lean, NanoDa and con-ron in verified mode. The negative controls exercise a changed statement and an incomplete proof.

The [verification summary](VERIFICATION_SUMMARY.md) records the local release checks. [GitHub Actions](https://github.com/SChen720/RainbowOddCycles/actions/workflows/verify.yml) runs the Linux checks on pushes and pull requests. [SOURCE_SHA256SUMS](SOURCE_SHA256SUMS) lists the distributed files and their digests.
