# Manuscript correspondence

The distributed manuscript is the **30 November 2026 (1130) revision** by Shuyan Chen and Luyi Li. The source file and compiled article appear together. [LaTeX](paper/manuscript.tex) · [PDF](paper/manuscript.pdf)

In the LaTeX source, lines 36–41 describe the graph model, lines 72–77 define the least integer thresholds and lines 79–87 state Theorem 1.1 with explicit $k\ge1$. Each length is odd and at least three. Repetitions are allowed.

| Part of this revision | Proof correspondence |
|---|---|
| Lemma 2.2, lines 181–221 | For $a=2k+1$ and $b=k^{2k+2}+k+1$, $(k+1)a!(b-1)^a+1$ suffices. `rainbow_matching_of_factorial_bound` uses the factorial sunflower estimate. A common assignment of edge indices on the tagged vertex/colour core rules out both vertex collisions and repeated colours. |
| Lemma 3.3, lines 355–398 | The endpoint estimate for a nonmonochromatic triangle works in an arbitrary host satisfying the forbidden-cycle hypothesis. The new precise path extension and triangle-prefix lemmas give the intermediate counts. |
| Theorem 3.5, lines 464–534 | `exists_edge_minimal_core` gives the reduction to $H_0$. `restore_triangle_mono_le_one_more` controls the monochromatic degree after restoring the triangle. Endpoint counting on $H_1$ needs no edge-minimality. `bounded_defect_bridge_manuscript` gives the stated sufficient order for integral defect. |
| Proof of Theorem 1.1, lines 539–587 | The lower bounds use sharp examples in the same graph class. For the upper bounds, `replacement_degree_loss` bounds the loss by $b$ for deleting vertices, and by $2b$ when also forbidding the remaining cycles’ colours. The new cycle avoids the other cycles and may be disjoint from the triangle it replaces. |

These refinements are proved in [ManuscriptRefinements.lean](PrescribedRainbowCycles/ManuscriptRefinements.lean) alongside the existing packing and bridge proofs. The declarations of the exact thresholds did not change.


The final source differs from the authors’ 1130 file only in the repository address in the acknowledgment.

| Version | SHA-256 |
|---|---|
| Authors’ 1130 input | `a43be9726802b762b1aff424c7283982ff05a47a838723e3720301ef5977089c` |
| Published LaTeX | `1a7b9f2f6caf1d5b998e1fd67b327239349886843dd2b7af34b20ecef5c5ecd8` |
| Published PDF | `69c5a4dfa517139230dd17bb31d0815f1f5a5427d889fc3060762e2bae294f0e` |

## Definition correspondence

| Manuscript object | Independent Challenge | Semantic check |
|---|---|---|
| Finite simple undirected edge-coloured graph | `ColouredGraph V C`, with `[Fintype V]` in forcing | Symmetric, irreflexive adjacency. No proper-colouring or complete-graph assumption. |
| Colour assigned to an unordered edge | Total `colour : V → V → C`, symmetric on edges | Nonedge values are ignored. A nonempty palette can extend an edge colouring arbitrarily; an edgeless graph can use a dummy colour. No finite ambient colour-type hypothesis. |
| Colour-degree | `paletteTo` and `colourDegree` | Finset of colours of actual adjacent edges; cardinality counts distinct colours, not edges. |
| Minimum colour-degree at least d | `MinimumColourDegreeAtLeast d` | Every vertex satisfies the bound. For the main results the graph order is positive. |
| Rainbow cycle of length ℓ | `RainbowCycle G ℓ` | ℓ≥3, injective vertices, adjacent cyclic successors via `finRotate`, injective edge colours. Includes the closing edge. |
| Prescribed disjoint family | `Packing G lengths` | A cycle for every index of `Fin k`; pairwise disjoint vertex sets; exact length at each index; repeated lengths allowed. |
| Globally rainbow union | `Packing.globallyRainbow` | Pairwise disjoint palettes across cycles, in addition to each cycle's built-in rainbow condition. |
| Universal forcing property | `Extremal.Forces global lengths n d` | Quantifies over every finite vertex type, every colour type, and every coloured graph of order n. `global=false` removes only the cross-cycle colour requirement. |
| Least threshold | `threshold`, `f`, `g` | Actual `Nat.find` minimum of that universal property, with a proved existence witness. Not defined to be the claimed formula. |
| Least INTEGER, including negatives | `IntegerForces`, `f_isLeast_integer`, `g_isLeast_integer` | A separate statement over all `d : ℤ` proves attainment and minimality. For k≥1, edgeless graphs rule out every nonpositive forcing threshold. |
| Integer ceiling/floor | `(n+k+1)/2`, `n/2+k` in ℕ | Submitted characterization theorems verify the integer rounding identities. |

Concrete foundation definitions in Challenge were extracted from the actual baseline sources. They were not imported from the proof development. Default Comparator recursively checks their declaration closure, not merely the printed names of `f` and `g`; `definition_names` is empty, so no concrete definition body is exempted as a definition hole.

## Main statements and quantifiers

In both independent environments, the `f_exact` interface is:

```lean
theorem f_exact {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3≤lengths i ∧ Odd (lengths i)) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n : ℕ, n₀≤n → ∀ hn : 0<n,
      f.{u,v} lengths n hn=(n+k+1)/2
```

`g_exact` has exactly the same parameters and quantifiers, with conclusion
`g.{u,v} lengths n hn=n/2+k`. `exact_thresholds` has their conjunction with a single common `n₀`. All three have universe parameters `[u, v]`. The length list is fixed before `n₀`; the universal graph quantifiers are inside the definition of the threshold. The order bound is not allowed to depend on a subsequently chosen graph or its colouring. The explicit proof argument `hn` changes no value by proof irrelevance.

| Manuscript statement / meaning | Registry declaration in `Solution.lean` | Preserved proof in `PrescribedRainbowCycles/ExactThresholds.lean` |
|---|---|---|
| Theorem 1.1, f equality | `RainbowOddCyclesRegistry.f_exact` | `PrescribedRainbowCycles.Extremal.f_exact`, line 287 |
| Theorem 1.1, g equality | `RainbowOddCyclesRegistry.g_exact` | `PrescribedRainbowCycles.Extremal.g_exact`, line 302 |
| Both equalities for sufficiently large n | `RainbowOddCyclesRegistry.exact_thresholds` | `PrescribedRainbowCycles.Extremal.exact_thresholds`, line 334 |
| Definition of f as the least integer | `RainbowOddCyclesRegistry.f_isLeast_integer` | `PrescribedRainbowCycles.Extremal.f_isLeast_integer` |
| Definition of g as the least integer | `RainbowOddCyclesRegistry.g_isLeast_integer` | `PrescribedRainbowCycles.Extremal.g_isLeast_integer` |
| Ceiling interpretation | `RainbowOddCyclesRegistry.ceil_half_characterization` | Same suffix in `PrescribedRainbowCycles.Extremal` |
| Floor interpretation | `RainbowOddCyclesRegistry.floor_half_characterization` | Same suffix in `PrescribedRainbowCycles.Extremal` |
| Attainability of both degree hypotheses | `RainbowOddCyclesRegistry.upper_hypotheses_nonvacuous` | Same suffix in `PrescribedRainbowCycles.Extremal` |
| Existence of a well-defined threshold | `PrescribedRainbowCycles.Extremal.forcing_exists` | Complete elementary proof in both environments |

All nine declarations are listed in `comparator.json`. Only the eight Registry declarations have deliberate Challenge holes. `forcing_exists` is compared as an explicit theorem because its separately elaborated proof terms need not be syntactically identical; this does not excuse its type or the Solution proof from checking. It is an existence witness in `Prop`, not a substituted threshold value or an assumed exact bound.

Running `python3 verify.py` generates full elaborated types, universe lists, direct dependencies, and transitive axioms for all 953 development/interface declarations in `verification/DECLARATIONS.json`. The five retained intermediate goal proofs are `rainbowMatchingGoal`, `globalTrianglePackingGoal`, `boundedDefectBridgeGoal`, `componentwiseUpperBoundGoal`, and `globalUpperBoundGoal` under `PrescribedRainbowCycles`. Their original goal predicates remain in `UnformalizedTargets.lean`.

## Vacuity and minimality

The proof that some threshold exists uses the vacuous forcing value d=n: no nonempty simple graph has colour-degree n. This establishes existence of a least threshold only. The main equalities also use actual lower-bound constructions and upper bounds. The submitted nonvacuity theorem exhibits an order-n graph satisfying both proposed upper-bound assumptions for n≥4k+4. Thus the main conclusions are not obtained merely by an impossible graph hypothesis.

The lower and upper bounds use the same arbitrary edge-coloured simple-graph class. The lower-bound witnesses are lifted into arbitrary vertex/colour universes, so the universe parameters do not remove the counterexamples needed for minimality. Integer minimality uses the edgeless graph to exclude negative thresholds, and is explicitly restricted to k≥1. The formal functions are defined for n>0; the paper's eventual-in-n theorem is unchanged, and no extension to the empty host is claimed.

## Fidelity verdict

For the two asymptotic equalities in Theorem 1.1 of the distributed manuscript, the independently inspected definitions, assumptions, quantifier order, integer minimality, and rounding interpretation faithfully match the preserved Lean statements. The staging interface introduces no mathematical strengthening or weakening. This conclusion is based on source inspection and actual statement comparison, not merely on compilation success.

This focused check does not certify every sentence or citation in the manuscript. Numerical n₀ constants, the full real-valued defect formulation, independent human peer review, and Palomar editorial approval are not claimed.

## Actual module dependency graph

Arrows point from a module to its project imports. The transitive closure of `ExactThresholds` contains the sixteen modules used to derive the thresholds. Declaration-level direct dependencies and full transitive axiom sets are generated in `verification/DECLARATIONS.json` by the audit.

```mermaid
graph TD
  ManuscriptRefinements --> UpperBounds
  Solution --> ExactThresholds
  Challenge --> Mathlib
  BoundedDefect --> SeedPaths
  ComponentwiseTriangles --> UpperBounds
  ExactThresholds --> ComponentwiseTriangles
  GlobalTrianglePacking --> TrianglePacking
  RainbowAverage --> RainbowPaths
  RainbowCMNO --> RainbowAverage
  RainbowMatching --> UnformalizedTargets
  RainbowMatching --> FiniteSunflower
  RainbowPaths --> GlobalTrianglePacking
  SeedPaths --> TrianglePaths
  TrianglePacking --> TriangleStability
  TrianglePaths --> RainbowCMNO
  TriangleStability --> RainbowMatching
  UnformalizedTargets --> Basic
  UpperBounds --> BoundedDefect
```
