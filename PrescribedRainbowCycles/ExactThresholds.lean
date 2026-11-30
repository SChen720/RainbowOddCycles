module

public import PrescribedRainbowCycles.ComponentwiseTriangles
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Int.Cast.Lemmas
/-! PALOMAR MODULE ROLE: Least integer thresholds and the exact asymptotic main theorems. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

namespace PrescribedRainbowCycles
namespace Extremal

/-- The exact universal forcing property, ranging over every finite simple
    edge-coloured graph of order n; proper colouring is NOT assumed. -/
def Forces {k : ℕ} (global : Bool) (lengths : Fin k → ℕ) (n d : ℕ) : Prop :=
  ∀ (V : Type u) (C : Type v) [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C), Fintype.card V=n → G.MinimumColourDegreeAtLeast d →
      ∃ P : Packing G lengths, global=true → P.globallyRainbow

/-- No colour-degree reaches the order of a nonempty finite simple graph. -/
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

/-- Well-definedness uses only positive graph order; threshold n always works. -/
theorem forcing_exists {k : ℕ} (global : Bool) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) : ∃ d, Forces.{u,v} global lengths n d := by
  refine ⟨n,?_⟩
  intro V C _ _ _ G hcard hd
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let x : V := Classical.arbitrary V
  have hx := colourDegree_lt_order G x
  have hx' := hd x
  omega

/-- The least nonnegative integer with the universal forcing property.
    Positivity of n is explicit; no value is assigned on the empty-graph case. -/
def threshold {k : ℕ} (global : Bool) (lengths : Fin k → ℕ) (n : ℕ) (hn : 0<n) : ℕ :=
  Nat.find (forcing_exists.{u,v} global lengths n hn)

/-- The paper's f: each component is rainbow, colours may repeat across components. -/
def f {k : ℕ} (lengths : Fin k → ℕ) (n : ℕ) (hn : 0<n) : ℕ :=
  threshold.{u,v} false lengths n hn

/-- The paper's g: the union of all components is rainbow. -/
def g {k : ℕ} (lengths : Fin k → ℕ) (n : ℕ) (hn : 0<n) : ℕ :=
  threshold.{u,v} true lengths n hn

/-- The minimum is attained by an actual universal forcing threshold. -/
theorem threshold_spec {k : ℕ} (global : Bool) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) : Forces.{u,v} global lengths n (threshold.{u,v} global lengths n hn) :=
  Nat.find_spec (forcing_exists.{u,v} global lengths n hn)

/-- Minimality among nonnegative integer thresholds. -/
theorem threshold_le {k : ℕ} (global : Bool) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) {d : ℕ} (hd : Forces.{u,v} global lengths n d) :
    threshold.{u,v} global lengths n hn ≤ d := Nat.find_min' _ hd


/-- Increasing the required minimum colour-degree preserves forcing. -/
theorem forces_mono {k : ℕ} {global : Bool} {lengths : Fin k → ℕ} {n d e : ℕ}
    (h : Forces.{u,v} global lengths n d) (hde : d≤e) : Forces.{u,v} global lengths n e := by
  intro V C _ _ _ G hn hd
  exact h V C G hn (fun x => hde.trans (hd x))

/-- The universal property is exactly the upper ray beginning at the minimum. -/
theorem forces_iff_threshold_le {k : ℕ} (global : Bool) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) (d : ℕ) :
    Forces.{u,v} global lengths n d ↔ threshold.{u,v} global lengths n hn ≤ d := by
  exact ⟨threshold_le global lengths n hn, fun h => forces_mono (threshold_spec global lengths n hn) h⟩

/-- A nonempty requested family cannot be forced at degree zero: the edgeless
    graph is an actual counterexample in every pair of universes. -/
theorem not_forces_zero {k : ℕ} (hk : 0<k) (global : Bool)
    (lengths : Fin k → ℕ) (n : ℕ) : ¬ Forces.{u,v} global lengths n 0 := by
  classical
  let E : ColouredGraph (ULift.{u} (Fin n)) (ULift.{v} Unit) := {
    adj := fun _ _ => False
    adj_symm := by intro x y h; exact h
    adj_irrefl := fun _ h => h
    colour := fun _ _ => ULift.up ()
    colour_symm := by intro x y h; exact h.elim }
  intro h
  obtain ⟨P,_⟩ := h _ _ E (by simp) (fun _ => Nat.zero_le _)
  let q : Fin k := ⟨0,hk⟩
  have hlen := (P.cycles q).length_ge_three
  exact (P.cycles q).adjacent ⟨0,by omega⟩

/-- The paper's forcing condition stated for an arbitrary integer threshold. -/
def IntegerForces {k : ℕ} (global : Bool) (lengths : Fin k → ℕ) (n : ℕ) (d : ℤ) : Prop :=
  ∀ (V : Type u) (C : Type v) [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C), Fintype.card V=n → (∀ x, d≤(G.colourDegree x : ℤ)) →
      ∃ P : Packing G lengths, global=true → P.globallyRainbow

/-- Negative thresholds have the same graph-theoretic effect as threshold zero. -/
theorem integerForces_iff_toNat {k : ℕ} (global : Bool) (lengths : Fin k → ℕ) (n : ℕ) (d : ℤ) :
    IntegerForces.{u,v} global lengths n d ↔ Forces.{u,v} global lengths n d.toNat := by
  constructor
  · intro h V C _ _ _ G hn hd
    exact h V C G hn (fun x => Int.toNat_le.mp (hd x))
  · intro h V C _ _ _ G hn hd
    exact h V C G hn (fun x => Int.toNat_le.mpr (hd x))

/-- The definition really is the least INTEGER in the manuscript, not only
    the least natural number. The nonempty length list is essential here. -/
theorem threshold_isLeast_integer {k : ℕ} (hk : 0<k) (global : Bool)
    (lengths : Fin k → ℕ) (n : ℕ) (hn : 0<n) :
    IntegerForces.{u,v} global lengths n (threshold.{u,v} global lengths n hn : ℤ) ∧
      ∀ d : ℤ, IntegerForces.{u,v} global lengths n d →
        (threshold.{u,v} global lengths n hn : ℤ) ≤ d := by
  constructor
  · apply (integerForces_iff_toNat global lengths n _).mpr
    simpa only [Int.toNat_natCast] using threshold_spec.{u,v} global lengths n hn
  · intro d hd
    have hdN := (integerForces_iff_toNat global lengths n d).mp hd
    have hnonneg : 0≤d := by
      by_contra h
      have he : d.toNat=0 := Int.toNat_eq_zero.mpr (by omega)
      rw [he] at hdN
      exact not_forces_zero.{u,v} hk global lengths n hdN
    have h := threshold_le global lengths n hn hdN
    exact (Int.ofNat_le.mpr h).trans_eq (Int.toNat_of_nonneg hnonneg)


section LiftWitness
variable {V C : Type}

/-- Rename vertices and colours into arbitrary universes; all graph data are retained. -/
def liftGraph (G : ColouredGraph V C) : ColouredGraph (ULift.{u} V) (ULift.{v} C) where
  adj x y := G.adj x.down y.down
  adj_symm := by intro x y h; exact G.adj_symm h
  adj_irrefl x := G.adj_irrefl x.down
  colour x y := ULift.up (G.colour x.down y.down)
  colour_symm := by intro x y h; exact congrArg ULift.up (G.colour_symm h)

/-- Universe renaming preserves every colour-degree exactly. -/
theorem liftGraph_degree [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) (x : ULift.{u} V) :
    (liftGraph.{u,v} G).colourDegree x=G.colourDegree x.down := by
  classical
  have he : (liftGraph.{u,v} G).paletteTo x Finset.univ =
      (G.paletteTo x.down Finset.univ).image (ULift.up : C → ULift.{v} C) := by
    ext c
    constructor
    · intro hc
      obtain ⟨y,_,ha,hy⟩ := ((liftGraph G).mem_paletteTo _ _ _).mp hc
      exact Finset.mem_image.mpr ⟨G.colour x.down y.down,
        (G.mem_paletteTo _ _ _).mpr ⟨y.down,Finset.mem_univ _,ha,rfl⟩,hy⟩
    · intro hc
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hc
      obtain ⟨y,_,hy,hcol⟩ := (G.mem_paletteTo _ _ _).mp ha
      exact ((liftGraph G).mem_paletteTo _ _ _).mpr ⟨ULift.up y,Finset.mem_univ _,hy,
        (congrArg ULift.up hcol).trans he⟩
  unfold ColouredGraph.colourDegree
  rw [he,Finset.card_image_of_injective _ (fun _ _ h => congrArg ULift.down h)]

/-- A cycle in the renamed graph is an actual cycle in the original graph. -/
def lowerCycle {G : ColouredGraph V C} {ℓ : ℕ} (R : RainbowCycle (liftGraph.{u,v} G) ℓ) :
    RainbowCycle G ℓ where
  length_ge_three := R.length_ge_three
  vertex i := (R.vertex i).down
  vertex_injective := fun _ _ h => R.vertex_injective (ULift.ext h)
  adjacent := R.adjacent
  colours_injective := fun _ _ h => R.colours_injective (congrArg ULift.up h)

/-- Renaming preserves the vertex and colour sets up to the corresponding bijections. -/
theorem lowerCycle_sets [DecidableEq V] [DecidableEq C] {G : ColouredGraph V C} {ℓ : ℕ}
    (R : RainbowCycle (liftGraph.{u,v} G) ℓ) :
    (lowerCycle R).vertices=R.vertices.image ULift.down ∧
    (lowerCycle R).colours=R.colours.image ULift.down := by
  constructor
  · simp only [RainbowCycle.vertices,lowerCycle,Finset.image_image,Function.comp_def]
  · simp only [RainbowCycle.colours,lowerCycle,liftGraph,Finset.image_image,Function.comp_def]

/-- Vertex-disjoint packing survives the inverse renaming. -/
def lowerPacking [DecidableEq V] [DecidableEq C] {G : ColouredGraph V C} {k : ℕ}
    {lengths : Fin k → ℕ} (P : Packing (liftGraph.{u,v} G) lengths) : Packing G lengths where
  cycles i := lowerCycle (P.cycles i)
  disjoint := by
    intro i j hij
    rw [(lowerCycle_sets _).1,(lowerCycle_sets _).1]
    exact (Finset.disjoint_image (fun _ _ h => ULift.ext h)).mpr (P.disjoint i j hij)

/-- Global rainbow-ness also survives the inverse colour bijection. -/
theorem lowerPacking_global [DecidableEq V] [DecidableEq C] {G : ColouredGraph V C} {k : ℕ}
    {lengths : Fin k → ℕ} (P : Packing (liftGraph.{u,v} G) lengths) (hP : P.globallyRainbow) :
    (lowerPacking P).globallyRainbow := by
  intro i j hij
  change Disjoint (lowerCycle (P.cycles i)).colours (lowerCycle (P.cycles j)).colours
  rw [(lowerCycle_sets _).2,(lowerCycle_sets _).2]
  exact (Finset.disjoint_image (fun _ _ h => ULift.ext h)).mpr (hP i j hij)

/-- Concrete finite sharpness examples refute the universal forcing property
    in every universe, without restricting its class of graphs. -/
theorem counterexample_not_forces [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) {k : ℕ} (global : Bool) (lengths : Fin k → ℕ) (n d : ℕ)
    (hn : Fintype.card V=n) (hd : G.MinimumColourDegreeAtLeast d)
    (hno : ¬∃ P : Packing G lengths, global=true → P.globallyRainbow) :
    ¬ Forces.{u,v} global lengths n d := by
  intro h
  obtain ⟨P,hP⟩ := h _ _ (liftGraph.{u,v} G) (by simpa using hn) (by
    intro x
    rw [liftGraph_degree]
    exact hd x.down)
  exact hno ⟨lowerPacking P,fun hg => lowerPacking_global P (hP hg)⟩

end LiftWitness


/-- The original componentwise sharpness graph refutes threshold ceil((n+k)/2)-1. -/
theorem componentwise_not_forcing {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hOdd : ∀ i, Odd (lengths i)) (n : ℕ) (hn : k+1≤n) :
    ¬ Forces.{u,v} false lengths n ((n+k+1)/2-1) := by
  have h := LowerBounds.componentwise_sharp_example n k hk hn lengths hOdd
  dsimp only at h
  apply counterexample_not_forces
    (LowerBounds.joinedBipartite (k-1) ((n-k+1)/2) (n-k+1-(n-k+1)/2))
    false lengths n _ h.1 h.2.1
  rintro ⟨P,_⟩
  exact h.2.2.2 ⟨P⟩

/-- The global palette obstruction, including the separate k=1 bipartite case. -/
theorem global_not_forcing {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hOdd : ∀ i, Odd (lengths i)) (n : ℕ) (hn : 2≤n) (hnk : 4*(k-1)≤n) :
    ¬ Forces.{u,v} true lengths n (n/2+k-1) := by
  by_cases he : k=1
  · subst k
    have h := LowerBounds.globally_sharp_example_one n hn lengths hOdd
    dsimp only at h
    have he : n/2+1-1=n/2 := by omega
    rw [he]
    apply counterexample_not_forces (LowerBounds.joinedBipartite 0 (n/2) (n-n/2))
      true lengths n _ h.1 h.2.1
    rintro ⟨P,hP⟩
    exact h.2.2.2 ⟨P,hP rfl⟩
  · have hk₂ : 2≤k := by omega
    have h := LowerBounds.globally_sharp_example n k hk₂ hnk lengths hOdd
    dsimp only at h
    apply counterexample_not_forces (LowerBounds.paletteGraph (k-1) (n/2) (n-n/2) (by omega))
      true lengths n _ h.1 h.2.1
    rintro ⟨P,hP⟩
    exact h.2.2.2 ⟨P,hP rfl⟩

/-- A counterexample forces the least threshold strictly above its degree. -/
theorem threshold_gt_of_not_forces {k : ℕ} (global : Bool) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) (d : ℕ) (h : ¬ Forces.{u,v} global lengths n d) :
    d < threshold.{u,v} global lengths n hn := by
  apply Nat.lt_of_not_ge
  intro hle
  exact h ((forces_iff_threshold_le global lengths n hn d).mpr hle)

/-- Sharp componentwise lower bound for the actual least threshold. -/
theorem f_lower {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hOdd : ∀ i, Odd (lengths i)) (n : ℕ) (hn : 0<n) (hnk : k+1≤n) :
    (n+k+1)/2 ≤ f.{u,v} lengths n hn := by
  have h := threshold_gt_of_not_forces false lengths n hn _
    (componentwise_not_forcing.{u,v} hk lengths hOdd n hnk)
  change (n+k+1)/2 ≤ threshold.{u,v} false lengths n hn
  omega

/-- Sharp global lower bound for the actual least threshold. -/
theorem g_lower {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hOdd : ∀ i, Odd (lengths i)) (n : ℕ) (hn : 0<n) (hn₂ : 2≤n) (hnk : 4*(k-1)≤n) :
    n/2+k ≤ g.{u,v} lengths n hn := by
  have h := threshold_gt_of_not_forces true lengths n hn _
    (global_not_forcing.{u,v} hk lengths hOdd n hn₂ hnk)
  change n/2+k ≤ threshold.{u,v} true lengths n hn
  omega

/-- Paper Theorem 1.1 (thm:main), f equality, with its sufficiently-large quantifiers and all
    prescribed lengths retained. Natural division is ceil((n+k)/2). -/
theorem f_exact {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3≤lengths i ∧ Odd (lengths i)) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n : ℕ, n₀≤n → ∀ hn : 0<n,
      f.{u,v} lengths n hn=(n+k+1)/2 := by
  obtain ⟨N,hN⟩ := componentwiseUpperBoundGoal.{u,v} k hk lengths hℓ
  refine ⟨N+4*k+4,by omega,?_⟩
  intro n hn₀ hn
  apply Nat.le_antisymm
  · apply threshold_le false lengths n hn
    intro V C _ _ _ G hcard hd
    obtain ⟨P⟩ := hN V C G (by omega) (by simpa only [hcard] using hd)
    exact ⟨P,by simp⟩
  · exact f_lower hk lengths (fun i => (hℓ i).2) n hn (by omega)

/-- Paper Theorem 1.1 (thm:main), g equality, for the globally rainbow union. -/
theorem g_exact {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3≤lengths i ∧ Odd (lengths i)) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n : ℕ, n₀≤n → ∀ hn : 0<n,
      g.{u,v} lengths n hn=n/2+k := by
  obtain ⟨N,hN⟩ := globalUpperBoundGoal.{u,v} k hk lengths hℓ
  refine ⟨N+4*k+4,by omega,?_⟩
  intro n hn₀ hn
  apply Nat.le_antisymm
  · apply threshold_le true lengths n hn
    intro V C _ _ _ G hcard hd
    obtain ⟨P,hP⟩ := hN V C G (by omega) (by simpa only [hcard] using hd)
    exact ⟨P,fun _ => hP⟩
  · exact g_lower hk lengths (fun i => (hℓ i).2) n hn (by omega) (by omega)

/-- The order relation between the two least thresholds stated in the introduction. -/
theorem f_le_g {k : ℕ} (lengths : Fin k → ℕ) (n : ℕ) (hn : 0<n) :
    f.{u,v} lengths n hn ≤ g.{u,v} lengths n hn := by
  apply threshold_le false lengths n hn
  intro V C _ _ _ G hcard hd
  obtain ⟨P,_⟩ := threshold_spec.{u,v} true lengths n hn V C G hcard hd
  exact ⟨P,by simp⟩

/-- Integer rounding for ceil((n+k)/2), characterized without a real-number coercion. -/
theorem ceil_half_characterization (n k d : ℕ) :
    (n+k+1)/2≤d ↔ n+k≤2*d := by omega

/-- Integer rounding for floor(n/2), characterized without a real-number coercion. -/
theorem floor_half_characterization (n d : ℕ) :
    d≤n/2 ↔ 2*d≤n := by omega

/-- Theorem 1.1 (thm:main): both exact thresholds with a common order bound
    chosen after the fixed prescribed length list and before any host graph. -/
theorem exact_thresholds {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3≤lengths i ∧ Odd (lengths i)) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n : ℕ, n₀≤n → ∀ hn : 0<n,
      f.{u,v} lengths n hn=(n+k+1)/2 ∧ g.{u,v} lengths n hn=n/2+k := by
  obtain ⟨N,hN,hf⟩ := f_exact.{u,v} hk lengths hℓ
  obtain ⟨M,_,hg⟩ := g_exact.{u,v} hk lengths hℓ
  exact ⟨N+M,by omega,fun n h hn => ⟨hf n (by omega) hn,hg n (by omega) hn⟩⟩

/-- f is the least integer threshold, including the original integer domain. -/
theorem f_isLeast_integer {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) :
    IntegerForces.{u,v} false lengths n (f.{u,v} lengths n hn : ℤ) ∧
      ∀ d : ℤ, IntegerForces.{u,v} false lengths n d → (f.{u,v} lengths n hn : ℤ)≤d :=
  threshold_isLeast_integer hk false lengths n hn

/-- g is the least integer threshold, including the original integer domain. -/
theorem g_isLeast_integer {k : ℕ} (hk : 1≤k) (lengths : Fin k → ℕ)
    (n : ℕ) (hn : 0<n) :
    IntegerForces.{u,v} true lengths n (g.{u,v} lengths n hn : ℤ) ∧
      ∀ d : ℤ, IntegerForces.{u,v} true lengths n d → (g.{u,v} lengths n hn : ℤ)≤d :=
  threshold_isLeast_integer hk true lengths n hn

/-- A concrete complete graph with distinct edge colours has degree n-1 at
    every vertex. This supplies nonvacuous high-degree host graphs. -/
theorem complete_graph_degree (n : ℕ) (x : Fin n) :
    (LowerBounds.hubJoinGraph (Finset.univ : Finset (Fin n)) (fun _ => false)).colourDegree x=n-1 := by
  rw [LowerBounds.hubJoinGraph_colourDegree]
  have he : Finset.univ.filter (fun w : Fin n => w≠x ∧
      (x∈(Finset.univ : Finset (Fin n)) ∨ w∈Finset.univ ∨ false≠false))=Finset.univ.erase x := by
    ext y
    simp
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ x)]
  simp

/-- Neither main upper bound is vacuous: for large n an actual order-n graph
    meets both colour-degree assumptions (and hence also any smaller bound). -/
theorem upper_hypotheses_nonvacuous (n k : ℕ) (hn : 4*k+4≤n) :
    ∃ G : ColouredGraph (Fin n) (Finset (Fin n)),
      G.MinimumColourDegreeAtLeast ((n+k+1)/2) ∧
      G.MinimumColourDegreeAtLeast (n/2+k) := by
  refine ⟨LowerBounds.hubJoinGraph Finset.univ (fun _ => false),?_,?_⟩
  · intro x
    rw [complete_graph_degree]
    omega
  · intro x
    rw [complete_graph_degree]
    omega

end Extremal
end PrescribedRainbowCycles
