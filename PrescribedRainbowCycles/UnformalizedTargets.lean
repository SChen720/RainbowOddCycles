module

public import PrescribedRainbowCycles.Basic
/-! PALOMAR MODULE ROLE: Precise statements of the five intermediate formalization goals. -/


@[expose] public section

/-!
# Manuscript target statements

Every declaration in this file is a definition of a proposition, NOT a proof.
`RainbowMatching.lean` proves `RainbowMatchingGoal`; `GlobalTrianglePacking.lean`
proves `GlobalTrianglePackingGoal`. `BoundedDefect.lean`, `UpperBounds.lean`, and
`ComponentwiseTriangles.lean` prove the remaining three targets. These definitions
themselves neither assert propositions nor add axioms.
The manuscript's exact upper bounds and quantifier dependencies are retained.
Natural subtraction in the bounded-defect hypothesis is equivalent to the integer
inequality because color-degrees are nonnegative.
-/

set_option autoImplicit false

universe u v

namespace PrescribedRainbowCycles.Unformalized

/-- Manuscript `lem:rainbow-matching`; proved by `rainbowMatchingGoal` in `RainbowMatching.lean`. -/
def RainbowMatchingGoal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, 0 < m ∧
    ∀ (V : Type u) (C : Type v) [Fintype V] [DecidableEq V] [DecidableEq C]
      (G : ColouredGraph V C),
      m ≤ (Finset.univ.filter (fun x : V => k ≤ G.colourDegree x)).card →
      Nonempty (RainbowMatching G k)

/-- Manuscript `lem:global-triangle-packing`; proved by `globalTrianglePackingGoal`. -/
def GlobalTrianglePackingGoal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n₀ : ℕ,
    ∀ (V : Type u) (C : Type v) [Fintype V] [DecidableEq V] [DecidableEq C]
      (G : ColouredGraph V C), n₀ ≤ Fintype.card V →
      G.MinimumColourDegreeAtLeast (Fintype.card V / 2 + k) →
      ∃ P : Packing G (fun _ : Fin k => 3), P.globallyRainbow

/-- Manuscript `thm:bridge`; proved by `boundedDefectBridgeGoal`, including a kernel-checked CMNO specialization. -/
def BoundedDefectBridgeGoal : Prop :=
  ∀ ℓ : ℕ, 5 ≤ ℓ → Odd ℓ → ∀ t : ℕ, ∃ m₀ : ℕ,
    ∀ (V : Type u) (C : Type v) [Fintype V] [DecidableEq V] [DecidableEq C]
      (G : ColouredGraph V C), m₀ ≤ Fintype.card V →
      G.MinimumColourDegreeAtLeast (Fintype.card V / 2 - t) →
      Nonempty (RainbowCycle G 3) → Nonempty (RainbowCycle G ℓ)

/-- Componentwise upper-bound half of `thm:main`; proved by `componentwiseUpperBoundGoal`. -/
def ComponentwiseUpperBoundGoal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ lengths : Fin k → ℕ,
    (∀ i, 3 ≤ lengths i ∧ Odd (lengths i)) → ∃ n₀ : ℕ,
    ∀ (V : Type u) (C : Type v) [Fintype V] [DecidableEq V] [DecidableEq C]
      (G : ColouredGraph V C), n₀ ≤ Fintype.card V →
      G.MinimumColourDegreeAtLeast ((Fintype.card V + k + 1) / 2) →
      Nonempty (Packing G lengths)

/-- Globally rainbow upper-bound half of `thm:main`; proved by `globalUpperBoundGoal`. -/
def GlobalUpperBoundGoal : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ lengths : Fin k → ℕ,
    (∀ i, 3 ≤ lengths i ∧ Odd (lengths i)) → ∃ n₀ : ℕ,
    ∀ (V : Type u) (C : Type v) [Fintype V] [DecidableEq V] [DecidableEq C]
      (G : ColouredGraph V C), n₀ ≤ Fintype.card V →
      G.MinimumColourDegreeAtLeast (Fintype.card V / 2 + k) →
      ∃ P : Packing G lengths, P.globallyRainbow

end PrescribedRainbowCycles.Unformalized
