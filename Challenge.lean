module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.Tauto
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Int.Cast.Lemmas

/-! Independent statements. Only the eight registered theorem bodies are deliberate holes. -/
set_option autoImplicit false
noncomputable section
@[expose] public section
attribute [local instance] Classical.propDecidable

universe u v

namespace PrescribedRainbowCycles

structure ColouredGraph (V : Type u) (C : Type v) where
  adj : V → V → Prop
  adj_symm : ∀ ⦃x y : V⦄, adj x y → adj y x
  adj_irrefl : ∀ x : V, ¬ adj x x
  colour : V → V → C
  colour_symm : ∀ ⦃x y : V⦄, adj x y → colour x y = colour y x

variable {V : Type u} {C : Type v}

structure RainbowCycle (G : ColouredGraph V C) (ℓ : ℕ) where
  length_ge_three : 3 ≤ ℓ
  vertex : Fin ℓ → V
  vertex_injective : Function.Injective vertex
  adjacent : ∀ i : Fin ℓ, G.adj (vertex i) (vertex (finRotate ℓ i))
  colours_injective :
    Function.Injective (fun i : Fin ℓ => G.colour (vertex i) (vertex (finRotate ℓ i)))

namespace RainbowCycle

def vertices [DecidableEq V] {G : ColouredGraph V C} {ℓ : ℕ}
    (R : RainbowCycle G ℓ) : Finset V :=
  (Finset.univ : Finset (Fin ℓ)).image R.vertex

def colours [DecidableEq C] {G : ColouredGraph V C} {ℓ : ℕ}
    (R : RainbowCycle G ℓ) : Finset C :=
  (Finset.univ : Finset (Fin ℓ)).image
    (fun i => G.colour (R.vertex i) (R.vertex (finRotate ℓ i)))

end RainbowCycle

structure Packing [DecidableEq V] (G : ColouredGraph V C)
    {k : ℕ} (lengths : Fin k → ℕ) where
  cycles : (i : Fin k) → RainbowCycle G (lengths i)
  disjoint : ∀ i j : Fin k, i ≠ j →
    Disjoint (cycles i).vertices (cycles j).vertices

namespace Packing

def globallyRainbow [DecidableEq V] [DecidableEq C]
    {G : ColouredGraph V C} {k : ℕ} {lengths : Fin k → ℕ}
    (P : Packing G lengths) : Prop :=
  ∀ i j : Fin k, i ≠ j →
    Disjoint (P.cycles i).colours (P.cycles j).colours

end Packing

namespace ColouredGraph

variable [Fintype V] [DecidableEq V] [DecidableEq C]

def paletteTo (G : ColouredGraph V C) (v : V) (W : Finset V) : Finset C := by
  classical
  exact (W.filter (fun w => G.adj v w)).image (fun w => G.colour v w)

def colourDegree (G : ColouredGraph V C) (v : V) : ℕ :=
  (G.paletteTo v Finset.univ).card

def MinimumColourDegreeAtLeast (G : ColouredGraph V C) (d : ℕ) : Prop :=
  ∀ v : V, d ≤ G.colourDegree v

end ColouredGraph
namespace Extremal
def Forces {k : ℕ} (global : Bool) (lengths : Fin k → ℕ) (n d : ℕ) : Prop :=
  ∀ (V : Type u) (C : Type v) [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C), Fintype.card V=n → G.MinimumColourDegreeAtLeast d →
      ∃ P : Packing G lengths, global=true → P.globallyRainbow

theorem colourDegree_lt_order {V : Type u} {C : Type v}
    [Fintype V] [DecidableEq V] [DecidableEq C] (G : ColouredGraph V C) (x : V) :
    G.colourDegree x < Fintype.card V := by
  classical
  have hs : Finset.univ.filter (G.adj x) ⊆ Finset.univ.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨by intro he; subst y; exact G.adj_irrefl x (Finset.mem_filter.mp hy).2,
      Finset.mem_univ _⟩
  have h₁ := (Finset.card_image_le (s := Finset.univ.filter (G.adj x)) (f := G.colour x)).trans
    (Finset.card_le_card hs)
  have h₂ := Finset.card_erase_add_one (Finset.mem_univ x)
  rw [Finset.card_univ] at h₂
  change G.colourDegree x ≤ (Finset.univ.erase x).card at h₁
  omega

theorem forcing_exists {k : ℕ} (global : Bool) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) : ∃ d, Forces.{u,v} global lengths n d := by
  refine ⟨n,?_⟩
  intro V C _ _ _ G hcard hd
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let x : V := Classical.arbitrary V
  have hx := colourDegree_lt_order G x
  have hx' := hd x
  omega

def threshold {k : ℕ} (global : Bool) (lengths : Fin k → ℕ) (n : ℕ) (hn : 0<n) : ℕ :=
  Nat.find (forcing_exists.{u,v} global lengths n hn)

def f {k : ℕ} (lengths : Fin k → ℕ) (n : ℕ) (hn : 0<n) : ℕ :=
  threshold.{u,v} false lengths n hn

def g {k : ℕ} (lengths : Fin k → ℕ) (n : ℕ) (hn : 0<n) : ℕ :=
  threshold.{u,v} true lengths n hn

def IntegerForces {k : ℕ} (global : Bool) (lengths : Fin k → ℕ) (n : ℕ) (d : ℤ) : Prop :=
  ∀ (V : Type u) (C : Type v) [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C), Fintype.card V=n → (∀ x, d≤(G.colourDegree x : ℤ)) →
      ∃ P : Packing G lengths, global=true → P.globallyRainbow

end Extremal
end PrescribedRainbowCycles

open PrescribedRainbowCycles PrescribedRainbowCycles.Extremal
namespace RainbowOddCyclesRegistry

theorem f_exact {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3≤lengths i ∧ Odd (lengths i)) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n : ℕ, n₀≤n → ∀ hn : 0<n,
      f.{u,v} lengths n hn=(n+k+1)/2 := by sorry

theorem g_exact {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3≤lengths i ∧ Odd (lengths i)) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n : ℕ, n₀≤n → ∀ hn : 0<n,
      g.{u,v} lengths n hn=n/2+k := by sorry

theorem exact_thresholds {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3≤lengths i ∧ Odd (lengths i)) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n : ℕ, n₀≤n → ∀ hn : 0<n,
      f.{u,v} lengths n hn=(n+k+1)/2 ∧ g.{u,v} lengths n hn=n/2+k := by sorry

theorem f_isLeast_integer {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) :
    IntegerForces.{u,v} false lengths n (f.{u,v} lengths n hn : ℤ) ∧
      ∀ d : ℤ, IntegerForces.{u,v} false lengths n d → (f.{u,v} lengths n hn : ℤ)≤d := by sorry

theorem g_isLeast_integer {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) :
    IntegerForces.{u,v} true lengths n (g.{u,v} lengths n hn : ℤ) ∧
      ∀ d : ℤ, IntegerForces.{u,v} true lengths n d → (g.{u,v} lengths n hn : ℤ)≤d := by sorry

theorem ceil_half_characterization (n k d : ℕ) :
    (n+k+1)/2≤d ↔ n+k≤2*d := by sorry

theorem floor_half_characterization (n d : ℕ) :
    d≤n/2 ↔ 2*d≤n := by sorry

theorem upper_hypotheses_nonvacuous (n k : ℕ) (hn : 4*k+4≤n) :
    ∃ G : ColouredGraph (Fin n) (Finset (Fin n)),
      G.MinimumColourDegreeAtLeast ((n+k+1)/2) ∧
      G.MinimumColourDegreeAtLeast (n/2+k) := by sorry

end RainbowOddCyclesRegistry
