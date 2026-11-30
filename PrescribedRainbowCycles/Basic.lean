module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.Tauto
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Union
/-! PALOMAR MODULE ROLE: Finite coloured graphs, cycles, packings, counting, and sharpness constructions. -/

set_option autoImplicit false

noncomputable section


@[expose] public section

/-!
# Prescribed vertex-disjoint rainbow odd cycles: formalization, stage 1

Source: `Vertex-disjoint rainbow odd cycles of prescribed length.tex`
(last uploaded revision, 19 November 2026).

Scope of this first file:
* explicit finite-graph/cycle/packing definitions;
* both concrete sharp lower-bound constructions with exact color-degrees;
* the color-degree bookkeeping for deleting vertices and forbidding colors;
* the rainbow-star and aligned-sunflower matching extraction steps.

This file is checked with the Lean/Mathlib versions pinned in this project.
See FORMALIZATION_STATUS.md and verification/ for the exact verified scope.
No proof placeholders or additional axioms are used.

The two principal UPPER-BOUND ingredients from the paper, the global
rainbow-triangle packing lemma and the bounded-defect odd-cycle bridge,
are not asserted as theorems in this file.
-/

universe u v

namespace PrescribedRainbowCycles

/-- A simple graph with an undirected edge coloring. Finiteness is imposed
by `[Fintype V]` in the color-degree definitions and finite-graph theorems.  The coloring
function is total for convenience; its values on nonedges are irrelevant. -/
structure ColouredGraph (V : Type u) (C : Type v) where
  adj : V → V → Prop
  adj_symm : ∀ ⦃x y : V⦄, adj x y → adj y x
  adj_irrefl : ∀ x : V, ¬ adj x x
  colour : V → V → C
  colour_symm : ∀ ⦃x y : V⦄, adj x y → colour x y = colour y x

variable {V : Type u} {C : Type v}

/-- A rainbow cycle with `ℓ` vertices. The permutation `finRotate ℓ`
specifies cyclic successor, including the closing edge from last to first.
The cycle's edge colors are required to be injective. -/
structure RainbowCycle (G : ColouredGraph V C) (ℓ : ℕ) where
  length_ge_three : 3 ≤ ℓ
  vertex : Fin ℓ → V
  vertex_injective : Function.Injective vertex
  adjacent : ∀ i : Fin ℓ, G.adj (vertex i) (vertex (finRotate ℓ i))
  colours_injective :
    Function.Injective (fun i : Fin ℓ => G.colour (vertex i) (vertex (finRotate ℓ i)))

namespace RainbowCycle

/-- The vertices belonging to a cycle. -/
def vertices [DecidableEq V] {G : ColouredGraph V C} {ℓ : ℕ}
    (R : RainbowCycle G ℓ) : Finset V :=
  (Finset.univ : Finset (Fin ℓ)).image R.vertex

/-- The edge colors belonging to a cycle. -/
def colours [DecidableEq C] {G : ColouredGraph V C} {ℓ : ℕ}
    (R : RainbowCycle G ℓ) : Finset C :=
  (Finset.univ : Finset (Fin ℓ)).image
    (fun i => G.colour (R.vertex i) (R.vertex (finRotate ℓ i)))

end RainbowCycle

/-- One individually rainbow cycle of each prescribed length, with
pairwise vertex-disjoint vertex sets. -/
structure Packing [DecidableEq V] (G : ColouredGraph V C)
    {k : ℕ} (lengths : Fin k → ℕ) where
  cycles : (i : Fin k) → RainbowCycle G (lengths i)
  disjoint : ∀ i j : Fin k, i ≠ j →
    Disjoint (cycles i).vertices (cycles j).vertices

namespace Packing

/-- In addition to being vertex-disjoint, cycles from different components
use disjoint palettes. Individual rainbow-ness is already built into
`RainbowCycle`. -/
def globallyRainbow [DecidableEq V] [DecidableEq C]
    {G : ColouredGraph V C} {k : ℕ} {lengths : Fin k → ℕ}
    (P : Packing G lengths) : Prop :=
  ∀ i j : Fin k, i ≠ j →
    Disjoint (P.cycles i).colours (P.cycles j).colours

end Packing

/-- Fundamental counting lemma: `k` pairwise disjoint finite sets, each
meeting a fixed set `hub`, require at least `k` elements in that hub.

This is the common pigeonhole argument behind both lower-bound examples
in the final section of the manuscript. -/
theorem disjoint_meeting_bound [DecidableEq V]
    {k : ℕ} (F : Fin k → Finset V) (hub : Finset V)
    (hMeet : ∀ i : Fin k, ∃ x : V, x ∈ F i ∧ x ∈ hub)
    (hDisjoint : ∀ i j : Fin k, i ≠ j → Disjoint (F i) (F j)) :
    k ≤ hub.card := by
  classical
  let pick : Fin k → V := fun i => Classical.choose (hMeet i)
  have pick_in (i : Fin k) : pick i ∈ F i :=
    (Classical.choose_spec (hMeet i)).1
  have pick_hub (i : Fin k) : pick i ∈ hub :=
    (Classical.choose_spec (hMeet i)).2
  let f : Fin k → hub := fun i => ⟨pick i, pick_hub i⟩
  have hf : Function.Injective f := by
    intro i j heq
    by_contra hij
    have hpi : pick i = pick j := congrArg Subtype.val heq
    have hj : pick i ∈ F j := by
      rw [hpi]
      exact pick_in j
    exact (Finset.disjoint_left.mp (hDisjoint i j hij)) (pick_in i) hj
  have hcard : Fintype.card (Fin k) ≤ Fintype.card hub :=
    Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

/-- Structural form of the componentwise lower-bound obstruction.
If every odd cycle meets a hub of size smaller than `k`, no packing of
`k` prescribed odd rainbow cycles can exist. -/
theorem no_odd_componentwise_packing [DecidableEq V]
    {k : ℕ} (G : ColouredGraph V C) (lengths : Fin k → ℕ)
    (hOdd : ∀ i : Fin k, Odd (lengths i))
    (hub : Finset V) (hSmall : hub.card < k)
    (hMeets : ∀ (ℓ : ℕ), Odd ℓ → ∀ R : RainbowCycle G ℓ,
      ∃ x : V, x ∈ R.vertices ∧ x ∈ hub) :
    ¬ Nonempty (Packing G lengths) := by
  intro hPacking
  rcases hPacking with ⟨P⟩
  have hCard : k ≤ hub.card := disjoint_meeting_bound
    (fun i => (P.cycles i).vertices) hub
    (fun i => hMeets (lengths i) (hOdd i) (P.cycles i))
    (fun i j hij => P.disjoint i j hij)
  omega

/-- Structural form of the globally rainbow lower-bound obstruction.
If each odd rainbow cycle uses one of fewer than `k` distinguished colors,
`k` vertex-disjoint odd cycles cannot have a globally rainbow union.
This differs from the vertex-hub argument in what is counted, not in the
pigeonhole principle. -/
theorem no_odd_global_packing [DecidableEq V] [DecidableEq C]
    {k : ℕ} (G : ColouredGraph V C) (lengths : Fin k → ℕ)
    (hOdd : ∀ i : Fin k, Odd (lengths i))
    (palette : Finset C) (hSmall : palette.card < k)
    (hMeets : ∀ (ℓ : ℕ), Odd ℓ → ∀ R : RainbowCycle G ℓ,
      ∃ α : C, α ∈ R.colours ∧ α ∈ palette) :
    ¬ ∃ P : Packing G lengths, P.globallyRainbow := by
  rintro ⟨P, hGlobal⟩
  have hCard : k ≤ palette.card := disjoint_meeting_bound
    (fun i => (P.cycles i).colours) palette
    (fun i => hMeets (lengths i) (hOdd i) (P.cycles i))
    (fun i j hij => hGlobal i j hij)
  omega

namespace ColouredGraph

variable [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Colors at vertex `v` on edges to vertices of `W`. -/
def paletteTo (G : ColouredGraph V C) (v : V) (W : Finset V) : Finset C := by
  classical
  exact (W.filter (fun w => G.adj v w)).image (fun w => G.colour v w)

/-- The paper's color-degree, without taking the global minimum. -/
def colourDegree (G : ColouredGraph V C) (v : V) : ℕ :=
  (G.paletteTo v Finset.univ).card

/-- A form of the minimum-color-degree bound avoiding a minimum over
an empty vertex type. -/
def MinimumColourDegreeAtLeast (G : ColouredGraph V C) (d : ℕ) : Prop :=
  ∀ v : V, d ≤ G.colourDegree v

omit [Fintype V] in
lemma paletteTo_union (G : ColouredGraph V C) (v : V)
    (A B : Finset V) :
    G.paletteTo v (A ∪ B) = G.paletteTo v A ∪ G.paletteTo v B := by
  classical
  simp only [paletteTo, Finset.filter_union, Finset.image_union]

omit [Fintype V] [DecidableEq V] in
lemma paletteTo_card_le (G : ColouredGraph V C) (v : V) (W : Finset V) :
    (G.paletteTo v W).card ≤ W.card := by
  classical
  unfold paletteTo
  exact (Finset.card_image_le).trans (Finset.card_filter_le W (fun w => G.adj v w))

/-- Deleting `S` vertices destroys at most `|S|` colors at each
remaining vertex; this is one of the two bookkeeping bounds in the final
packing argument of the manuscript. -/
theorem colour_degree_after_vertex_deletion
    (G : ColouredGraph V C) (v : V) (S : Finset V) :
    G.colourDegree v ≤
      (G.paletteTo v (Finset.univ \ S)).card + S.card := by
  classical
  have hcover : (Finset.univ \ S) ∪ S = (Finset.univ : Finset V) := by
    ext x
    simp
  have hfirst :
      G.paletteTo v Finset.univ =
        G.paletteTo v (Finset.univ \ S) ∪ G.paletteTo v S := by
    calc
      G.paletteTo v Finset.univ =
          G.paletteTo v ((Finset.univ \ S) ∪ S) := by rw [hcover]
      _ = G.paletteTo v (Finset.univ \ S) ∪ G.paletteTo v S :=
        G.paletteTo_union v _ _
  unfold colourDegree
  rw [hfirst]
  calc
    (G.paletteTo v (Finset.univ \ S) ∪ G.paletteTo v S).card
        ≤ (G.paletteTo v (Finset.univ \ S)).card + (G.paletteTo v S).card :=
          Finset.card_union_le _ _
    _ ≤ (G.paletteTo v (Finset.univ \ S)).card + S.card := by
      exact Nat.add_le_add_left (G.paletteTo_card_le v S) _

/-- A second independent loss: forbidding a palette `P` destroys at most
`|P|` additional incident colors. -/
theorem colour_degree_after_vertices_and_colours
    (G : ColouredGraph V C) (v : V)
    (S : Finset V) (P : Finset C) :
    G.colourDegree v ≤
      ((G.paletteTo v (Finset.univ \ S)) \ P).card + S.card + P.card := by
  classical
  let A : Finset C := G.paletteTo v (Finset.univ \ S)
  have hdecomp : (A \ P) ∪ (A ∩ P) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hcolour : A.card ≤ (A \ P).card + P.card := by
    calc
      A.card = ((A \ P) ∪ (A ∩ P)).card := by rw [hdecomp]
      _ ≤ (A \ P).card + (A ∩ P).card := Finset.card_union_le _ _
      _ ≤ (A \ P).card + P.card := by
        exact Nat.add_le_add_left
          (Finset.card_le_card (Finset.inter_subset_right)) _
  have hvertex := G.colour_degree_after_vertex_deletion v S
  dsimp [A] at hcolour
  omega

end ColouredGraph

namespace RainbowCycle

@[simp] theorem card_vertices [DecidableEq V] {G : ColouredGraph V C} {ℓ : ℕ}
    (R : RainbowCycle G ℓ) : R.vertices.card = ℓ := by
  simpa [vertices] using Finset.card_image_of_injective Finset.univ R.vertex_injective

@[simp] theorem card_colours [DecidableEq C] {G : ColouredGraph V C} {ℓ : ℕ}
    (R : RainbowCycle G ℓ) : R.colours.card = ℓ := by
  simpa [colours] using Finset.card_image_of_injective Finset.univ R.colours_injective

end RainbowCycle

namespace Packing

/-- Global rainbow-ness is injectivity of the colors of all indexed cycle edges. -/
theorem globallyRainbow_iff_injective [DecidableEq V] [DecidableEq C]
    {G : ColouredGraph V C} {k : ℕ} {lengths : Fin k → ℕ}
    (P : Packing G lengths) :
    P.globallyRainbow ↔ Function.Injective
      (fun p : (Σ i : Fin k, Fin (lengths i)) =>
        G.colour ((P.cycles p.1).vertex p.2)
          ((P.cycles p.1).vertex (finRotate (lengths p.1) p.2))) := by
  constructor
  · intro h ⟨i, a⟩ ⟨j, b⟩ heq
    dsimp only at heq
    by_cases hij : i = j
    · subst j
      have hab : a = b := (P.cycles i).colours_injective heq
      subst b
      rfl
    · exfalso
      apply (Finset.disjoint_left.mp (h i j hij))
        (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      rw [heq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
  · intro h i j hij
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hj
    have hp : (⟨i, a⟩ : Σ i : Fin k, Fin (lengths i)) = ⟨j, b⟩ :=
      h (ha.trans hb.symm)
    exact hij (congrArg Sigma.fst hp)

end Packing

namespace ColouredGraph

theorem mem_paletteTo [DecidableEq C] (G : ColouredGraph V C)
    (v : V) (W : Finset V) (c : C) :
    c ∈ G.paletteTo v W ↔ ∃ w ∈ W, G.adj v w ∧ G.colour v w = c := by
  classical
  simp [paletteTo, and_assoc]

/-- Delete the vertices of `S` and all edges whose colors belong to `P`. -/
def deleteVerticesAndColours (G : ColouredGraph V C) (S : Finset V) (P : Finset C) :
    ColouredGraph {v : V // v ∉ S} C where
  adj x y := G.adj x.1 y.1 ∧ G.colour x.1 y.1 ∉ P
  adj_symm := by
    intro x y h
    exact ⟨G.adj_symm h.1, by rw [← G.colour_symm h.1]; exact h.2⟩
  adj_irrefl x h := G.adj_irrefl x.1 h.1
  colour x y := G.colour x.1 y.1
  colour_symm := by
    intro x y h
    exact G.colour_symm h.1

theorem palette_deleteVerticesAndColours [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) (S : Finset V) (P : Finset C) (v : {v : V // v ∉ S}) :
    (G.deleteVerticesAndColours S P).paletteTo v Finset.univ =
      G.paletteTo v.1 (Finset.univ \ S) \ P := by
  classical
  ext c
  constructor
  · intro h
    obtain ⟨w, _, hw, hc⟩ := (mem_paletteTo _ _ _ _).mp h
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_paletteTo _ _ _ _).mpr ⟨w.1, ?_, hw.1, hc⟩, ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, w.2⟩
    · change G.colour v.1 w.1 = c at hc
      rw [← hc]
      exact hw.2
  · intro h
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp h
    obtain ⟨w, hw, hadj, hc⟩ := (mem_paletteTo _ _ _ _).mp hmem
    apply (mem_paletteTo _ _ _ _).mpr
    refine ⟨⟨w, (Finset.mem_sdiff.mp hw).2⟩, Finset.mem_univ _, ?_, hc⟩
    exact ⟨hadj, by change G.colour v.1 w ∉ P; rwa [hc]⟩

theorem minimumColourDegree_after_deletion [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) (S : Finset V) (P : Finset C) (d : ℕ)
    (hd : G.MinimumColourDegreeAtLeast d) :
    (G.deleteVerticesAndColours S P).MinimumColourDegreeAtLeast
      (d - (S.card + P.card)) := by
  intro v
  have hloss := G.colour_degree_after_vertices_and_colours v.1 S P
  have hv := hd v.1
  change d - (S.card + P.card) ≤
    ((G.deleteVerticesAndColours S P).paletteTo v Finset.univ).card
  rw [palette_deleteVerticesAndColours]
  omega

end ColouredGraph

namespace RainbowCycle

/-- A cycle survives deletion when its vertices and colors avoid the deleted sets. -/
def surviveDeletion [DecidableEq V] [DecidableEq C] {G : ColouredGraph V C}
    {ℓ : ℕ} (R : RainbowCycle G ℓ) (S : Finset V) (P : Finset C)
    (hV : Disjoint R.vertices S) (hC : Disjoint R.colours P) :
    RainbowCycle (G.deleteVerticesAndColours S P) ℓ where
  length_ge_three := R.length_ge_three
  vertex i := ⟨R.vertex i, fun h => Finset.disjoint_left.mp hV
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)) h⟩
  vertex_injective := by
    intro i j h
    exact R.vertex_injective (congrArg Subtype.val h)
  adjacent i := ⟨R.adjacent i, fun h => Finset.disjoint_left.mp hC
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)) h⟩
  colours_injective := R.colours_injective

end RainbowCycle

/-- An odd cyclic sequence cannot alternate between two sides at every step. -/
theorem odd_cycle_same_side {ℓ : ℕ} (hOdd : Odd ℓ) (side : Fin ℓ → Bool) :
    ∃ i, side i = side (finRotate ℓ i) := by
  classical
  by_contra h
  have hpair (i : Fin ℓ) : (side i).toNat + (side (finRotate ℓ i)).toNat = 1 := by
    have hne : side i ≠ side (finRotate ℓ i) := fun heq => h ⟨i, heq⟩
    cases hi : side i <;> cases hj : side (finRotate ℓ i) <;> simp_all
  have hs := congrArg (fun f : Fin ℓ → ℕ => ∑ i, f i) (funext hpair)
  have hr := Equiv.sum_comp (finRotate ℓ) (fun i => (side i).toNat)
  simp only [Finset.sum_add_distrib, hr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one] at hs
  exact (Nat.not_even_iff_odd.mpr hOdd) ⟨∑ i, (side i).toNat, hs.symm⟩

/-- If the graph outside a hub is bipartite, every odd rainbow cycle meets the hub. -/
theorem odd_cycle_meets_hub [DecidableEq V] (G : ColouredGraph V C)
    (hub : Finset V) (side : V → Bool)
    (hCross : ∀ x y, G.adj x y → x ∉ hub → y ∉ hub → side x ≠ side y)
    {ℓ : ℕ} (hOdd : Odd ℓ) (R : RainbowCycle G ℓ) :
    ∃ x, x ∈ R.vertices ∧ x ∈ hub := by
  obtain ⟨i, hi⟩ := odd_cycle_same_side hOdd (side ∘ R.vertex)
  by_cases hx : R.vertex i ∈ hub
  · exact ⟨R.vertex i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hx⟩
  · have hy : R.vertex (finRotate ℓ i) ∈ hub := by
      by_contra hy
      exact hCross _ _ (R.adjacent i) hx hy hi
    exact ⟨R.vertex (finRotate ℓ i),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), hy⟩

/-- If deleting a palette leaves only cross edges, every odd rainbow cycle uses that palette. -/
theorem odd_cycle_meets_palette [DecidableEq C] (G : ColouredGraph V C)
    (palette : Finset C) (side : V → Bool)
    (hCross : ∀ x y, G.adj x y → G.colour x y ∉ palette → side x ≠ side y)
    {ℓ : ℕ} (hOdd : Odd ℓ) (R : RainbowCycle G ℓ) :
    ∃ c, c ∈ R.colours ∧ c ∈ palette := by
  classical
  obtain ⟨i, hi⟩ := odd_cycle_same_side hOdd (side ∘ R.vertex)
  refine ⟨G.colour (R.vertex i) (R.vertex (finRotate ℓ i)),
    Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
  by_contra hc
  exact hCross _ _ (R.adjacent i) hc hi

namespace LowerBounds

/-- The join of a hub clique with the complete bipartite graph specified by `side`
on its complement. Each edge is colored by its unordered pair of endpoints. -/
def hubJoinGraph [DecidableEq V] (hub : Finset V) (side : V → Bool) :
    ColouredGraph V (Finset V) where
  adj x y := x ≠ y ∧ (x ∈ hub ∨ y ∈ hub ∨ side x ≠ side y)
  adj_symm := by
    intro x y h
    refine ⟨Ne.symm h.1, ?_⟩
    rcases h.2 with hx | hy | hs
    · exact Or.inr (Or.inl hx)
    · exact Or.inl hy
    · exact Or.inr (Or.inr (Ne.symm hs))
  adj_irrefl x h := h.1 rfl
  colour x y := {x, y}
  colour_symm := by intros; exact Finset.pair_comm _ _

/-- The actual joined graph, with fresh colors, excludes the required odd packing. -/
theorem hubJoinGraph_no_packing [DecidableEq V] {k : ℕ}
    (hub : Finset V) (side : V → Bool) (lengths : Fin k → ℕ)
    (hOdd : ∀ i, Odd (lengths i)) (hSmall : hub.card < k) :
    ¬ Nonempty (Packing (hubJoinGraph hub side) lengths) := by
  apply no_odd_componentwise_packing (hubJoinGraph hub side) lengths hOdd hub hSmall
  intro ℓ hℓ R
  apply odd_cycle_meets_hub _ hub side _ hℓ R
  intro x y h hx hy
  exact h.2.resolve_left hx |>.resolve_left hy

theorem incident_pair_injective [DecidableEq V] (v : V) :
    Function.Injective (fun w : V => ({v, w} : Finset V)) := by
  intro x y h
  dsimp only at h
  have hx : x ∈ ({v, y} : Finset V) := by rw [← h]; simp
  have hy : y ∈ ({v, x} : Finset V) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact hx.trans hy.symm
    · exact hy.symm
  · exact hx

theorem hubJoinGraph_colourDegree [Fintype V] [DecidableEq V]
    (hub : Finset V) (side : V → Bool) (v : V) :
    (hubJoinGraph hub side).colourDegree v =
      (Finset.univ.filter (fun w => w ≠ v ∧
        (v ∈ hub ∨ w ∈ hub ∨ side v ≠ side w))).card := by
  classical
  unfold ColouredGraph.colourDegree ColouredGraph.paletteTo
  change ((Finset.univ.filter (fun w => (hubJoinGraph hub side).adj v w)).image
    (fun w => ({v, w} : Finset V))).card = _
  rw [Finset.card_image_of_injective _ (incident_pair_injective v)]
  congr 1
  apply Finset.filter_congr
  intro w _
  change (v ≠ w ∧ (v ∈ hub ∨ w ∈ hub ∨ side v ≠ side w)) ↔ _
  simp only [ne_comm]

abbrev HubVertices (h a b : ℕ) := Fin h ⊕ (Fin a ⊕ Fin b)

def hubVertices (h a b : ℕ) : Finset (HubVertices h a b) :=
  Finset.univ.map Function.Embedding.inl

def hubSides {h a b : ℕ} : HubVertices h a b → Bool
  | .inl _ => false
  | .inr (.inl _) => false
  | .inr (.inr _) => true

def joinedBipartite (h a b : ℕ) := hubJoinGraph (hubVertices h a b) hubSides

theorem joinedBipartite_degree_left (h a b : ℕ) (v : Fin a) :
    (joinedBipartite h a b).colourDegree (.inr (.inl v)) = h + b := by
  classical
  rw [joinedBipartite, hubJoinGraph_colourDegree]
  have hset :
      Finset.univ.filter (fun w : HubVertices h a b => w ≠ .inr (.inl v) ∧
        (Sum.inr (Sum.inl v) ∈ hubVertices h a b ∨
          w ∈ hubVertices h a b ∨ hubSides (h := h) (b := b) (Sum.inr (Sum.inl v)) ≠ hubSides w)) =
      (Finset.univ : Finset (Fin h)).disjSum
        ((∅ : Finset (Fin a)).disjSum Finset.univ) := by
    ext w
    rcases w with w | (w | w) <;> simp [hubVertices, hubSides]
  rw [hset]
  simp

theorem joinedBipartite_degree_right (h a b : ℕ) (v : Fin b) :
    (joinedBipartite h a b).colourDegree (.inr (.inr v)) = h + a := by
  classical
  rw [joinedBipartite, hubJoinGraph_colourDegree]
  have hset :
      Finset.univ.filter (fun w : HubVertices h a b => w ≠ .inr (.inr v) ∧
        (Sum.inr (Sum.inr v) ∈ hubVertices h a b ∨
          w ∈ hubVertices h a b ∨
            hubSides (h := h) (a := a) (Sum.inr (Sum.inr v)) ≠ hubSides w)) =
      (Finset.univ : Finset (Fin h)).disjSum
        ((Finset.univ : Finset (Fin a)).disjSum ∅) := by
    ext w
    rcases w with w | (w | w) <;> simp [hubVertices, hubSides]
  rw [hset]
  simp

theorem joinedBipartite_degree_hub (h a b : ℕ) (v : Fin h) :
    (joinedBipartite h a b).colourDegree (.inl v) = h + a + b - 1 := by
  classical
  rw [joinedBipartite, hubJoinGraph_colourDegree]
  have hset :
      Finset.univ.filter (fun w : HubVertices h a b => w ≠ .inl v ∧
        (Sum.inl v ∈ hubVertices h a b ∨ w ∈ hubVertices h a b ∨
          hubSides (a := a) (b := b) (Sum.inl v) ≠ hubSides w)) =
      (Finset.univ : Finset (HubVertices h a b)).erase (.inl v) := by
    ext w
    simp [hubVertices]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [HubVertices, Nat.add_assoc]

theorem joinedBipartite_minimum (h a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (joinedBipartite h a b).MinimumColourDegreeAtLeast (h + a) ∧
      ∃ v, (joinedBipartite h a b).colourDegree v = h + a := by
  constructor
  · intro v
    rcases v with v | (v | v)
    · rw [joinedBipartite_degree_hub]
      omega
    · rw [joinedBipartite_degree_left]
      omega
    · rw [joinedBipartite_degree_right]
  · exact ⟨.inr (.inr ⟨0, by omega⟩), joinedBipartite_degree_right h a b _⟩

/-- The manuscript's componentwise sharpness example, including exact order and minimum.
For naturals, `(n + k + 1) / 2` is the integer ceiling of `(n + k) / 2`. -/
theorem componentwise_sharp_example (n k : ℕ) (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    (lengths : Fin k → ℕ) (hOdd : ∀ i, Odd (lengths i)) :
    let h := k - 1
    let a := (n - k + 1) / 2
    let b := n - k + 1 - a
    Fintype.card (HubVertices h a b) = n ∧
      (joinedBipartite h a b).MinimumColourDegreeAtLeast ((n + k + 1) / 2 - 1) ∧
      (∃ v, (joinedBipartite h a b).colourDegree v = (n + k + 1) / 2 - 1) ∧
      ¬ Nonempty (Packing (joinedBipartite h a b) lengths) := by
  dsimp only
  have ha : 0 < (n - k + 1) / 2 := by omega
  have hab : (n - k + 1) / 2 ≤ n - k + 1 - (n - k + 1) / 2 := by omega
  have hd : k - 1 + (n - k + 1) / 2 = (n + k + 1) / 2 - 1 := by omega
  have hmin := joinedBipartite_minimum (k - 1) _ _ ha hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [HubVertices, Fintype.card_sum, Fintype.card_fin]
    omega
  · simpa only [hd] using hmin.1
  · simpa only [hd] using hmin.2
  · apply hubJoinGraph_no_packing _ _ lengths hOdd
    simp only [hubVertices, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega

/-- Two representatives of every residue ensure a distinct neighbor of every desired color. -/
theorem exists_distinct_residue_neighbor (r a : ℕ) (hr : 0 < r) (ha : 2 * r ≤ a)
    (v : Fin a) (c : Fin r) :
    ∃ w : Fin a, w ≠ v ∧ (v.val + w.val) % r = c.val := by
  let t := (c.val + r - v.val % r) % r
  have ht : t < r := Nat.mod_lt _ hr
  have hv : v.val % r < r := Nat.mod_lt _ hr
  have hbase : (v.val + t) % r = c.val := by
    calc
      (v.val + t) % r = (v.val % r + (c.val + r - v.val % r)) % r := by
        simp only [t, Nat.add_mod, Nat.mod_mod]
      _ = (c.val + r) % r := by congr 1; omega
      _ = c.val := by simp [Nat.mod_eq_of_lt c.isLt]
  by_cases heq : (⟨t, by omega⟩ : Fin a) = v
  · refine ⟨⟨t + r, by omega⟩, ?_, ?_⟩
    · intro h
      have hvval := congrArg Fin.val heq
      have hwval := congrArg Fin.val h
      dsimp only at hvval hwval
      omega
    · change (v.val + (t + r)) % r = c.val
      rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      exact hbase
  · exact ⟨⟨t, by omega⟩, heq, hbase⟩

/-- The second extremal construction: fresh cross-edge colors and a shared residue palette. -/
def paletteGraph (r a b : ℕ) (hr : 0 < r) :
    ColouredGraph (Fin a ⊕ Fin b) (Finset (Fin a ⊕ Fin b) ⊕ Fin r) where
  adj x y := x ≠ y
  adj_symm := by intro x y h; exact Ne.symm h
  adj_irrefl _ h := h rfl
  colour x y := match x, y with
    | .inl i, .inl j => .inr ⟨(i.val + j.val) % r, Nat.mod_lt _ hr⟩
    | .inr i, .inr j => .inr ⟨(i.val + j.val) % r, Nat.mod_lt _ hr⟩
    | _, _ => .inl {x, y}
  colour_symm := by
    intro x y _
    rcases x with x | x <;> rcases y with y | y <;>
      simp [Nat.add_comm, Finset.pair_comm]

theorem paletteGraph_no_global_packing (r a b : ℕ) (hr : 0 < r)
    {k : ℕ} (hk : r < k) (lengths : Fin k → ℕ) (hOdd : ∀ i, Odd (lengths i)) :
    ¬ ∃ P : Packing (paletteGraph r a b hr) lengths, P.globallyRainbow := by
  let palette : Finset (Finset (Fin a ⊕ Fin b) ⊕ Fin r) :=
    Finset.univ.map Function.Embedding.inr
  apply no_odd_global_packing _ lengths hOdd palette
  · simpa [palette] using hk
  · intro ℓ hℓ R
    apply odd_cycle_meets_palette _ palette Sum.isLeft _ hℓ R
    intro x y hadj hc
    rcases x with x | x <;> rcases y with y | y <;>
      simp_all [paletteGraph, palette]

theorem paletteGraph_palette_left (r a b : ℕ) (hr : 0 < r) (ha : 2 * r ≤ a)
    (v : Fin a) :
    (paletteGraph r a b hr).paletteTo (.inl v) Finset.univ =
      ((Finset.univ : Finset (Fin b)).image
        (fun w => ({Sum.inl v, Sum.inr w} : Finset (Fin a ⊕ Fin b)))).disjSum
          Finset.univ := by
  classical
  ext c
  rcases c with c | c
  · simp [ColouredGraph.mem_paletteTo, paletteGraph, Sum.exists]
  · simp only [Finset.inr_mem_disjSum, Finset.mem_univ, iff_true]
    obtain ⟨w, hne, hc⟩ := exists_distinct_residue_neighbor r a hr ha v c
    apply (ColouredGraph.mem_paletteTo _ _ _ _).mpr
    refine ⟨.inl w, Finset.mem_univ _, ?_, ?_⟩
    · exact fun h => hne (Sum.inl.inj h).symm
    · change Sum.inr (⟨(v.val + w.val) % r, _⟩ : Fin r) = Sum.inr c
      congr 1
      exact Fin.ext hc

theorem paletteGraph_palette_right (r a b : ℕ) (hr : 0 < r) (hb : 2 * r ≤ b)
    (v : Fin b) :
    (paletteGraph r a b hr).paletteTo (.inr v) Finset.univ =
      ((Finset.univ : Finset (Fin a)).image
        (fun w => ({Sum.inr v, Sum.inl w} : Finset (Fin a ⊕ Fin b)))).disjSum
          Finset.univ := by
  classical
  ext c
  rcases c with c | c
  · simp [ColouredGraph.mem_paletteTo, paletteGraph, Sum.exists]
  · simp only [Finset.inr_mem_disjSum, Finset.mem_univ, iff_true]
    obtain ⟨w, hne, hc⟩ := exists_distinct_residue_neighbor r b hr hb v c
    apply (ColouredGraph.mem_paletteTo _ _ _ _).mpr
    refine ⟨.inr w, Finset.mem_univ _, ?_, ?_⟩
    · exact fun h => hne (Sum.inr.inj h).symm
    · change Sum.inr (⟨(v.val + w.val) % r, _⟩ : Fin r) = Sum.inr c
      congr 1
      exact Fin.ext hc

theorem paletteGraph_degree_left (r a b : ℕ) (hr : 0 < r) (ha : 2 * r ≤ a)
    (v : Fin a) : (paletteGraph r a b hr).colourDegree (.inl v) = b + r := by
  unfold ColouredGraph.colourDegree
  rw [paletteGraph_palette_left r a b hr ha, Finset.card_disjSum]
  have hi : Function.Injective (fun w : Fin b =>
      ({Sum.inl v, Sum.inr w} : Finset (Fin a ⊕ Fin b))) :=
    (incident_pair_injective (Sum.inl v)).comp Sum.inr_injective
  rw [Finset.card_image_of_injective _ hi]
  simp

theorem paletteGraph_degree_right (r a b : ℕ) (hr : 0 < r) (hb : 2 * r ≤ b)
    (v : Fin b) : (paletteGraph r a b hr).colourDegree (.inr v) = a + r := by
  unfold ColouredGraph.colourDegree
  rw [paletteGraph_palette_right r a b hr hb, Finset.card_disjSum]
  have hi : Function.Injective (fun w : Fin a =>
      ({Sum.inr v, Sum.inl w} : Finset (Fin a ⊕ Fin b))) :=
    (incident_pair_injective (Sum.inr v)).comp Sum.inl_injective
  rw [Finset.card_image_of_injective _ hi]
  simp

theorem paletteGraph_minimum (r a b : ℕ) (hr : 0 < r)
    (ha : 2 * r ≤ a) (hb : 2 * r ≤ b) (hab : a ≤ b) :
    (paletteGraph r a b hr).MinimumColourDegreeAtLeast (a + r) ∧
      ∃ v, (paletteGraph r a b hr).colourDegree v = a + r := by
  constructor
  · intro v
    rcases v with v | v
    · rw [paletteGraph_degree_left r a b hr ha]
      omega
    · rw [paletteGraph_degree_right r a b hr hb]
  · exact ⟨.inr ⟨0, by omega⟩, paletteGraph_degree_right r a b hr hb _⟩

/-- The global sharpness construction for `k ≥ 2`, with an explicit sufficient size. -/
theorem globally_sharp_example (n k : ℕ) (hk : 2 ≤ k) (hn : 4 * (k - 1) ≤ n)
    (lengths : Fin k → ℕ) (hOdd : ∀ i, Odd (lengths i)) :
    let hr : 0 < k - 1 := by omega
    let G := paletteGraph (k - 1) (n / 2) (n - n / 2) hr
    Fintype.card (Fin (n / 2) ⊕ Fin (n - n / 2)) = n ∧
      G.MinimumColourDegreeAtLeast (n / 2 + k - 1) ∧
      (∃ v, G.colourDegree v = n / 2 + k - 1) ∧
      ¬ ∃ P : Packing G lengths, P.globallyRainbow := by
  dsimp only
  have hr : 0 < k - 1 := by omega
  have ha : 2 * (k - 1) ≤ n / 2 := by omega
  have hb : 2 * (k - 1) ≤ n - n / 2 := by omega
  have hab : n / 2 ≤ n - n / 2 := by omega
  have hd : n / 2 + (k - 1) = n / 2 + k - 1 := by omega
  have hmin := paletteGraph_minimum (k - 1) _ _ hr ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · simpa only [hd] using hmin.1
  · simpa only [hd] using hmin.2
  · exact paletteGraph_no_global_packing _ _ _ hr (by omega) lengths hOdd

/-- For one prescribed odd cycle the balanced bipartite construction handles global sharpness. -/
theorem globally_sharp_example_one (n : ℕ) (hn : 2 ≤ n)
    (lengths : Fin 1 → ℕ) (hOdd : ∀ i, Odd (lengths i)) :
    let G := joinedBipartite 0 (n / 2) (n - n / 2)
    Fintype.card (HubVertices 0 (n / 2) (n - n / 2)) = n ∧
      G.MinimumColourDegreeAtLeast (n / 2) ∧
      (∃ v, G.colourDegree v = n / 2) ∧
      ¬ ∃ P : Packing G lengths, P.globallyRainbow := by
  dsimp only
  have ha : 0 < n / 2 := by omega
  have hab : n / 2 ≤ n - n / 2 := by omega
  have hmin := joinedBipartite_minimum 0 (n / 2) (n - n / 2) ha hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [HubVertices, Fintype.card_sum, Fintype.card_fin]
    omega
  · simpa using hmin.1
  · simpa using hmin.2
  · rintro ⟨P, _⟩
    apply hubJoinGraph_no_packing (hubVertices 0 (n / 2) (n - n / 2))
      hubSides lengths hOdd (by simp [hubVertices])
    exact ⟨P⟩

end LowerBounds

/-- `k` edges with pairwise disjoint endpoints and pairwise distinct colors. -/
structure RainbowMatching [DecidableEq V] (G : ColouredGraph V C) (k : ℕ) where
  left : Fin k → V
  right : Fin k → V
  adjacent : ∀ i, G.adj (left i) (right i)
  disjoint : ∀ i j, i ≠ j →
    Disjoint ({left i, right i} : Finset V) {left j, right j}
  colours_injective : Function.Injective (fun i => G.colour (left i) (right i))

/-- A star with `k` incident edges of distinct colors. -/
structure RainbowStar (G : ColouredGraph V C) (k : ℕ) where
  center : V
  leaf : Fin k → V
  adjacent : ∀ i, G.adj center (leaf i)
  colours_injective : Function.Injective (fun i => G.colour center (leaf i))

namespace RainbowStar

def edgeRecord [DecidableEq V] [DecidableEq C] {G : ColouredGraph V C} {k : ℕ}
    (S : RainbowStar G k) (i : Fin k) : Finset (V ⊕ C) :=
  {Sum.inl S.center, Sum.inl (S.leaf i), Sum.inr (G.colour S.center (S.leaf i))}

def record [DecidableEq V] [DecidableEq C] {G : ColouredGraph V C} {k : ℕ}
    (S : RainbowStar G k) : Finset (V ⊕ C) :=
  Finset.univ.biUnion S.edgeRecord

end RainbowStar

/-- The diagonal extraction step in the manuscript's sunflower proof.
This does not assert the existence of the sunflower or of the common labeling. -/
theorem rainbowMatching_of_aligned_sunflower [DecidableEq V] [DecidableEq C]
    {G : ColouredGraph V C} {k : ℕ} (stars : Fin k → RainbowStar G k)
    (core : Finset (V ⊕ C)) (label : V ⊕ C → Fin k)
    (hInter : ∀ i j, i ≠ j → (stars i).record ∩ (stars j).record ⊆ core)
    (hLabel : ∀ i e z, z ∈ core → z ∈ (stars i).edgeRecord e → label z = e) :
    Nonempty (RainbowMatching G k) := by
  have hNoCommon (i j : Fin k) (hij : i ≠ j) (z : V ⊕ C)
      (hi : z ∈ (stars i).edgeRecord i) (hj : z ∈ (stars j).edgeRecord j) : False := by
    have hzi : z ∈ (stars i).record :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
    have hzj : z ∈ (stars j).record :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
    have hz := hInter i j hij (Finset.mem_inter.mpr ⟨hzi, hzj⟩)
    exact hij ((hLabel i i z hz hi).symm.trans (hLabel j j z hz hj))
  refine ⟨{
    left := fun i => (stars i).center
    right := fun i => (stars i).leaf i
    adjacent := fun i => (stars i).adjacent i
    disjoint := ?_
    colours_injective := ?_ }⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hNoCommon i j hij (.inl x)
      (by simpa [RainbowStar.edgeRecord] using hx)
      (by simpa [RainbowStar.edgeRecord] using hy)
  · intro i j heq
    dsimp only at heq
    by_contra hij
    apply hNoCommon i j hij (.inr (G.colour (stars i).center ((stars i).leaf i)))
    · simp [RainbowStar.edgeRecord]
    · simp [RainbowStar.edgeRecord, heq]

theorem exists_rainbowStar [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) (v : V) (k : ℕ) (hk : k ≤ G.colourDegree v) :
    ∃ S : RainbowStar G k, S.center = v := by
  classical
  obtain ⟨colors⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin k) (β := ↥(G.paletteTo v Finset.univ))
    (by simpa [ColouredGraph.colourDegree] using hk)
  have hrep (i : Fin k) : ∃ w, G.adj v w ∧ G.colour v w = (colors i).val := by
    obtain ⟨w, _, hadj, hc⟩ := (G.mem_paletteTo v Finset.univ _).mp (colors i).property
    exact ⟨w, hadj, hc⟩
  let leaf (i : Fin k) := Classical.choose (hrep i)
  have hleaf (i : Fin k) : G.adj v (leaf i) ∧ G.colour v (leaf i) = (colors i).val :=
    Classical.choose_spec (hrep i)
  refine ⟨{
    center := v
    leaf := leaf
    adjacent := fun i => (hleaf i).1
    colours_injective := ?_ }, rfl⟩
  intro i j heq
  apply colors.injective
  apply Subtype.ext
  rw [← (hleaf i).2, ← (hleaf j).2]
  exact heq

namespace RainbowStar

theorem leaf_injective {G : ColouredGraph V C} {k : ℕ} (S : RainbowStar G k) :
    Function.Injective S.leaf := by
  intro i j h
  exact S.colours_injective (congrArg (G.colour S.center) h)

theorem card_record [DecidableEq V] [DecidableEq C] {G : ColouredGraph V C}
    {k : ℕ} (hk : 0 < k) (S : RainbowStar G k) : S.record.card = 2 * k + 1 := by
  classical
  let : NeZero k := ⟨by omega⟩
  have hset : S.record =
      (insert S.center (Finset.univ.image S.leaf)).disjSum
        (Finset.univ.image (fun i => G.colour S.center (S.leaf i))) := by
    ext z
    rcases z with z | z <;> simp [record, edgeRecord, exists_or, eq_comm]
  have hnot : S.center ∉ Finset.univ.image S.leaf := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact G.adj_irrefl S.center (by simpa only [hi] using S.adjacent i)
  rw [hset, Finset.card_disjSum, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ S.leaf_injective,
    Finset.card_image_of_injective _ S.colours_injective]
  simp
  omega

end RainbowStar

end PrescribedRainbowCycles
