module
public import PrescribedRainbowCycles.ExactThresholds
set_option autoImplicit false
noncomputable section
@[expose] public section
universe u v

open PrescribedRainbowCycles PrescribedRainbowCycles.Extremal
namespace RainbowOddCyclesRegistry

theorem f_exact {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3≤lengths i ∧ Odd (lengths i)) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n : ℕ, n₀≤n → ∀ hn : 0<n,
      f.{u,v} lengths n hn=(n+k+1)/2 :=
  PrescribedRainbowCycles.Extremal.f_exact.{u,v} hk lengths hℓ

theorem g_exact {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3≤lengths i ∧ Odd (lengths i)) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n : ℕ, n₀≤n → ∀ hn : 0<n,
      g.{u,v} lengths n hn=n/2+k :=
  PrescribedRainbowCycles.Extremal.g_exact.{u,v} hk lengths hℓ

theorem exact_thresholds {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3≤lengths i ∧ Odd (lengths i)) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n : ℕ, n₀≤n → ∀ hn : 0<n,
      f.{u,v} lengths n hn=(n+k+1)/2 ∧ g.{u,v} lengths n hn=n/2+k :=
  PrescribedRainbowCycles.Extremal.exact_thresholds.{u,v} hk lengths hℓ

theorem f_isLeast_integer {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) :
    IntegerForces.{u,v} false lengths n (f.{u,v} lengths n hn : ℤ) ∧
      ∀ d : ℤ, IntegerForces.{u,v} false lengths n d → (f.{u,v} lengths n hn : ℤ)≤d :=
  PrescribedRainbowCycles.Extremal.f_isLeast_integer.{u,v} hk lengths n hn

theorem g_isLeast_integer {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) :
    IntegerForces.{u,v} true lengths n (g.{u,v} lengths n hn : ℤ) ∧
      ∀ d : ℤ, IntegerForces.{u,v} true lengths n d → (g.{u,v} lengths n hn : ℤ)≤d :=
  PrescribedRainbowCycles.Extremal.g_isLeast_integer.{u,v} hk lengths n hn

theorem ceil_half_characterization (n k d : ℕ) :
    (n+k+1)/2≤d ↔ n+k≤2*d :=
  PrescribedRainbowCycles.Extremal.ceil_half_characterization n k d

theorem floor_half_characterization (n d : ℕ) :
    d≤n/2 ↔ 2*d≤n :=
  PrescribedRainbowCycles.Extremal.floor_half_characterization n d

theorem upper_hypotheses_nonvacuous (n k : ℕ) (hn : 4*k+4≤n) :
    ∃ G : ColouredGraph (Fin n) (Finset (Fin n)),
      G.MinimumColourDegreeAtLeast ((n+k+1)/2) ∧
      G.MinimumColourDegreeAtLeast (n/2+k) :=
  PrescribedRainbowCycles.Extremal.upper_hypotheses_nonvacuous n k hn

end RainbowOddCyclesRegistry
