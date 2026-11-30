module

public import PrescribedRainbowCycles.RainbowPaths
/-! PALOMAR MODULE ROLE: Averaging estimates for rainbow paths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

namespace PrescribedRainbowCycles
namespace BridgeProof

open TriangleProof
open scoped BigOperators
variable {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : ColouredGraph V C)


/-- Spokes with colours unique within the specified neighbour set. -/
def uniqueSpokes (v : V) (X : Finset V) : Finset V :=
  X.filter (fun x => ∀ z ∈ X, G.colour v z = G.colour v x → z=x)

/-- The incoming edges not counted by the separating colour set. -/
def unseparated (v : V) (X : Finset V) (y : V) : Finset V :=
  X.filter (fun x => G.adj x y ∧ G.colour x y = G.colour v x)

/-- Pointwise colour counting, before the average is taken. -/
theorem sigma_degree_count (v y : V) (X : Finset V) :
    G.colourDegree y + X.card ≤ Fintype.card V +
      (sigmaColours G v X y).card + (unseparated G v X y).card := by
  classical
  have hp : G.paletteTo y X ⊆ sigmaColours G v X y ∪
      (unseparated G v X y).image (fun x => G.colour x y) := by
    intro c hc
    obtain ⟨x,hx,ha,he⟩ := (G.mem_paletteTo _ _ _).mp hc
    have ha' := G.adj_symm ha
    have he' := (G.colour_symm ha').trans he
    by_cases hcol : G.colour x y = G.colour v x
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨x,Finset.mem_filter.mpr ⟨hx,ha',hcol⟩,he'⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x,Finset.mem_filter.mpr ⟨hx,ha',hcol⟩,he'⟩)
  have h₁ := colourDegree_le_palette_add_cover G y X (Finset.univ \ X) (by
    intro z _
    by_cases hz : z ∈ X
    · exact Or.inl hz
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hz⟩))
  have h₂ := (Finset.card_le_card hp).trans (Finset.card_union_le _ _)
  have h₃ := Finset.card_image_le (s := unseparated G v X y) (f := fun x => G.colour x y)
  have h₄ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  rw [Finset.card_univ] at h₄
  omega


/-- In a colour-reduced graph, a repeated outgoing spoke colour forces that
    spoke to be unique at its centre. -/
theorem unseparated_unique (hr : ColourReduced G) (v y : V) (X : Finset V)
    (hX : ∀ x ∈ X, G.adj v x) (hy : y ≠ v) :
    unseparated G v X y ⊆ uniqueSpokes G v X := by
  intro x hx
  obtain ⟨hxX,hxy,hcol⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxX,?_⟩
  rcases hr v x (hX x hxX) with hv | hx
  · intro z hz he
    exact hv z (hX z hz) he
  · exfalso
    apply hy
    apply hx y hxy
    exact hcol.trans (G.colour_symm (hX x hxX))


/-- Double counting the unseparated edges; the centre is excluded from `Y`,
    which accounts for the essential `R-1` term. -/
theorem unseparated_sum (hr : ColourReduced G) (v : V) (X Y : Finset V)
    (hX : ∀ x ∈ X, G.adj v x) (hv : v ∉ Y) (R : ℕ)
    (hm : ∀ x c, (monoNeighbours G x c).card ≤ R) :
    (∑ y ∈ Y, (unseparated G v X y).card) ≤ (R-1)*(uniqueSpokes G v X).card := by
  classical
  let r := fun x y => G.adj x y ∧ G.colour x y = G.colour v x
  have he : (∑ y ∈ Y, (unseparated G v X y).card) =
      ∑ x ∈ X, (Y.filter (r x)).card := by
    simp only [unseparated, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hb : ∀ x ∈ X, (Y.filter (r x)).card ≤
      if x ∈ uniqueSpokes G v X then R-1 else 0 := by
    intro x hx
    by_cases hk : x ∈ uniqueSpokes G v X
    · rw [ite_eq_left hk]
      have hs : insert v (Y.filter (r x)) ⊆ monoNeighbours G x (G.colour v x) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.adj_symm (hX x hx),
            G.colour_symm (G.adj_symm (hX x hx))⟩
        · obtain ⟨_,ha,hc⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hc⟩
      have hc := (Finset.card_le_card hs).trans (hm x (G.colour v x))
      rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_filter,not_and] using
        (fun h : v ∈ Y => fun _ => hv h))] at hc
      omega
    · rw [ite_eq_right hk]
      apply Nat.le_zero.mpr
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyY,ha,hc⟩ := Finset.mem_filter.mp hy
      exact hk (unseparated_unique G hr v y X hX (by intro he; subst y; exact hv hyY)
        (Finset.mem_filter.mpr ⟨hx,ha,hc⟩))
  rw [he]
  apply (Finset.sum_le_sum hb).trans
  have hs : X.filter (fun x => x ∈ uniqueSpokes G v X) = uniqueSpokes G v X := by
    ext x
    simp only [Finset.mem_filter,uniqueSpokes]
    tauto
  rw [← Finset.sum_filter,hs]
  simp [Nat.mul_comm]


/-- A spoke-local version of the average lemma in division-free form. This also covers
    empty `Y`; applications obtain an actual average only when `Y` is nonempty. -/
theorem average_sigma (hr : ColourReduced G) (v : V) (X Y : Finset V)
    (hX : ∀ x ∈ X, G.adj v x) (hv : v ∉ Y) (d R : ℕ)
    (hd : ∀ y ∈ Y, d ≤ G.colourDegree y)
    (hm : ∀ x c, (monoNeighbours G x c).card ≤ R) :
    d*Y.card + X.card*Y.card ≤ Fintype.card V*Y.card +
      (∑ y ∈ Y, (sigmaColours G v X y).card) + (R-1)*(uniqueSpokes G v X).card := by
  have hp : ∀ y ∈ Y, d+X.card ≤ Fintype.card V +
      (sigmaColours G v X y).card + (unseparated G v X y).card := by
    intro y hy
    exact (Nat.add_le_add_right (hd y hy) _).trans (sigma_degree_count G v y X)
  have h := Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
  have hbad := unseparated_sum G hr v X Y hX hv R hm
  nlinarith


/-- A monochromatic spoke class of size at least two contributes no unique
    spokes; when it has size at most one the multiplier `R-1` vanishes. -/
theorem uniqueSpokes_mono_union (v : V) (c : C) (X : Finset V) :
    ((monoNeighbours G v c).card-1) *
      (uniqueSpokes G v (X ∪ monoNeighbours G v c)).card ≤
    ((monoNeighbours G v c).card-1) * X.card := by
  classical
  by_cases hR : (monoNeighbours G v c).card ≤ 1
  · have hzero : (monoNeighbours G v c).card-1=0 := by omega
    simp [hzero]
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxU,hunique⟩ := Finset.mem_filter.mp hx
  rcases Finset.mem_union.mp hxU with hxX | hxM
  · exact hxX
  exfalso
  apply hR
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have hea : a=x := hunique a (Finset.mem_union_right _ ha)
    ((Finset.mem_filter.mp ha).2.2.trans (Finset.mem_filter.mp hxM).2.2.symm)
  have heb : b=x := hunique b (Finset.mem_union_right _ hb)
    ((Finset.mem_filter.mp hb).2.2.trans (Finset.mem_filter.mp hxM).2.2.symm)
  exact hea.trans heb.symm

/-- Exactly the paper's `X'`: a spoke colour unique in the entire neighbourhood
    of the centre, not just within the chosen spoke set. -/
def globalUniqueSpokes (v : V) (X : Finset V) : Finset V :=
  X.filter (fun x => ∀ z, G.adj v z → G.colour v z=G.colour v x → z=x)

/-- Unseparated edges originate at globally unique spokes in a reduced graph. -/
theorem unseparated_global_unique (hr : ColourReduced G) (v y : V) (X : Finset V)
    (hX : ∀ x∈X, G.adj v x) (hy : y≠v) :
    unseparated G v X y ⊆ globalUniqueSpokes G v X := by
  intro x hx
  obtain ⟨hxX,hxy,hcol⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hxX,?_⟩
  rcases hr v x (hX x hxX) with hv | hx
  · exact hv
  · exact False.elim (hy (hx y hxy (hcol.trans (G.colour_symm (hX x hxX)))))

/-- Total unseparated-edge bound with the exact globally unique spoke set. -/
theorem unseparated_global_sum (hr : ColourReduced G) (v : V) (X Y : Finset V)
    (hX : ∀ x ∈ X, G.adj v x) (hv : v ∉ Y) (R : ℕ)
    (hm : ∀ x c, (monoNeighbours G x c).card ≤ R) :
    (∑ y ∈ Y, (unseparated G v X y).card) ≤ (R-1)*(globalUniqueSpokes G v X).card := by
  classical
  let r := fun x y => G.adj x y ∧ G.colour x y = G.colour v x
  have he : (∑ y ∈ Y, (unseparated G v X y).card) =
      ∑ x ∈ X, (Y.filter (r x)).card := by
    simp only [unseparated, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hb : ∀ x ∈ X, (Y.filter (r x)).card ≤
      if x ∈ globalUniqueSpokes G v X then R-1 else 0 := by
    intro x hx
    by_cases hk : x ∈ globalUniqueSpokes G v X
    · rw [ite_eq_left hk]
      have hs : insert v (Y.filter (r x)) ⊆ monoNeighbours G x (G.colour v x) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.adj_symm (hX x hx),
            G.colour_symm (G.adj_symm (hX x hx))⟩
        · obtain ⟨_,ha,hc⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hc⟩
      have hc := (Finset.card_le_card hs).trans (hm x (G.colour v x))
      rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_filter,not_and] using
        (fun h : v ∈ Y => fun _ => hv h))] at hc
      omega
    · rw [ite_eq_right hk]
      apply Nat.le_zero.mpr
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyY,ha,hc⟩ := Finset.mem_filter.mp hy
      exact hk (unseparated_global_unique G hr v y X hX (by intro he; subst y; exact hv hyY)
        (Finset.mem_filter.mpr ⟨hx,ha,hc⟩))
  rw [he]
  apply (Finset.sum_le_sum hb).trans
  have hs : X.filter (fun x => x ∈ globalUniqueSpokes G v X) = globalUniqueSpokes G v X := by
    ext x
    simp only [Finset.mem_filter,globalUniqueSpokes]
    tauto
  rw [← Finset.sum_filter,hs]
  simp [Nat.mul_comm]



/-- Exact division-free version of manuscript `lem:average`, using globally unique spokes. -/
theorem average_sigma_global (hr : ColourReduced G) (v : V) (X Y : Finset V)
    (hX : ∀ x ∈ X, G.adj v x) (hv : v ∉ Y) (d R : ℕ)
    (hd : ∀ y ∈ Y, d ≤ G.colourDegree y)
    (hm : ∀ x c, (monoNeighbours G x c).card ≤ R) :
    d*Y.card + X.card*Y.card ≤ Fintype.card V*Y.card +
      (∑ y ∈ Y, (sigmaColours G v X y).card) + (R-1)*(globalUniqueSpokes G v X).card := by
  have hp : ∀ y ∈ Y, d+X.card ≤ Fintype.card V +
      (sigmaColours G v X y).card + (unseparated G v X y).card := by
    intro y hy
    exact (Nat.add_le_add_right (hd y hy) _).trans (sigma_degree_count G v y X)
  have h := Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
  have hbad := unseparated_global_sum G hr v X Y hX hv R hm
  nlinarith



end BridgeProof
end PrescribedRainbowCycles
