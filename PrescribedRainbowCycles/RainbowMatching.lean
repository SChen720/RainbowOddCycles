module

public import PrescribedRainbowCycles.UnformalizedTargets
public import PrescribedRainbowCycles.FiniteSunflower
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
/-! PALOMAR MODULE ROLE: Rainbow matching extraction. -/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v w

namespace PrescribedRainbowCycles

namespace MatchingProof

variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C]
variable {G : ColouredGraph V C} {k : ℕ}

theorem record_toLeft (hk : 0 < k) (S : RainbowStar G k) :
    S.record.toLeft = insert S.center (Finset.univ.image S.leaf) := by
  classical
  let : NeZero k := ⟨by omega⟩
  ext x
  simp [RainbowStar.record, RainbowStar.edgeRecord, exists_or, eq_comm]

theorem record_vertices_card (hk : 0 < k) (S : RainbowStar G k) :
    S.record.toLeft.card = k + 1 := by
  classical
  have hnot : S.center ∉ Finset.univ.image S.leaf := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact G.adj_irrefl S.center (by simpa only [hi] using S.adjacent i)
  rw [record_toLeft hk S, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ S.leaf_injective]
  simp

theorem center_mem_record (hk : 0 < k) (S : RainbowStar G k) :
    Sum.inl S.center ∈ S.record := by
  have h : S.center ∈ S.record.toLeft := by rw [record_toLeft hk S]; simp
  simpa using h

/-- At most `k+1` distinct centers can give the same star record. -/
theorem record_fiber_bound {I : Type w} (hk : 0 < k) (W : Finset I)
    (stars : I → RainbowStar G k)
    (hCenters : Set.InjOn (fun i => (stars i).center) W)
    (A : Finset (V ⊕ C)) (hA : A ∈ W.image (fun i => (stars i).record)) :
    (W.filter (fun i => (stars i).record = A)).card ≤ k + 1 := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hA
  have hbound : (W.filter (fun j => (stars j).record = A)).card ≤ A.toLeft.card := by
    apply Finset.card_le_card_of_injOn (fun j => (stars j).center)
    · intro j hj
      obtain ⟨_, hjA⟩ := Finset.mem_filter.mp hj
      apply Finset.mem_toLeft.mpr
      rw [← hjA]
      exact center_mem_record hk (stars j)
    · intro j hj l hl heq
      exact hCenters (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hl).1 heq
  exact hbound.trans_eq (by rw [← hi, record_vertices_card hk (stars i)])

/-- Many distinct centers force many distinct records, with the manuscript's factor `k+1`. -/
theorem many_distinct_records {I : Type w} (hk : 0 < k) (W : Finset I)
    (stars : I → RainbowStar G k)
    (hCenters : Set.InjOn (fun i => (stars i).center) W) :
    W.card ≤ (k + 1) * (W.image (fun i => (stars i).record)).card := by
  classical
  exact Finset.card_le_mul_card_image W (k + 1)
    (fun A hA => record_fiber_bound hk W stars hCenters A hA)

/-- Away from the center, a vertex/color belongs to exactly one edge of a rainbow star. -/
theorem edgeRecord_unique_off_center (S : RainbowStar G k) (z : V ⊕ C)
    (hz : z ≠ Sum.inl S.center) {e f : Fin k}
    (he : z ∈ S.edgeRecord e) (hf : z ∈ S.edgeRecord f) : e = f := by
  rcases z with x | c
  · have hx : x ≠ S.center := fun h => hz (congrArg Sum.inl h)
    have he' : x = S.leaf e := by simpa [RainbowStar.edgeRecord, hx] using he
    have hf' : x = S.leaf f := by simpa [RainbowStar.edgeRecord, hx] using hf
    exact S.leaf_injective (he'.symm.trans hf')
  · have he' : c = G.colour S.center (S.leaf e) := by
      simpa [RainbowStar.edgeRecord] using he
    have hf' : c = G.colour S.center (S.leaf f) := by
      simpa [RainbowStar.edgeRecord] using hf
    exact S.colours_injective (he'.symm.trans hf')

theorem core_card_bounds (hk : 0 < k) (S : RainbowStar G k) (core : Finset (V ⊕ C))
    (hCore : core ⊆ S.record) : core.card ≤ 2 * k + 1 ∧ core.toLeft.card ≤ k + 1 := by
  constructor
  · exact (Finset.card_le_card hCore).trans_eq (S.card_record hk)
  · exact (Finset.card_le_card (Finset.toLeft_subset_toLeft hCore)).trans_eq (record_vertices_card hk S)

/-- Discarding stars centered in the core removes at most the number of core vertices. -/
theorem card_discard_core_centers {I : Type w} (W : Finset I)
    (stars : I → RainbowStar G k)
    (hCenters : Set.InjOn (fun i => (stars i).center) W) (core : Finset (V ⊕ C)) :
    W.card ≤ (W.filter (fun i => Sum.inl (stars i).center ∉ core)).card + core.toLeft.card := by
  classical
  have hbad : (W.filter (fun i => Sum.inl (stars i).center ∈ core)).card ≤ core.toLeft.card := by
    apply Finset.card_le_card_of_injOn (fun i => (stars i).center)
    · intro i hi
      exact Finset.mem_toLeft.mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj heq
      exact hCenters (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 heq
  have hsum := Finset.card_filter_add_card_filter_not (s := W)
    (fun i => Sum.inl (stars i).center ∈ core)
  omega

/-- The common core is uniquely labeled by edge positions once the center is outside it. -/
theorem exists_core_label (S : RainbowStar G k) (core : Finset (V ⊕ C))
    (hCore : core ⊆ S.record) (hCenter : Sum.inl S.center ∉ core) :
    ∃ label : core → Fin k, ∀ z : core,
      z.val ∈ S.edgeRecord (label z) ∧
        ∀ e, z.val ∈ S.edgeRecord e → label z = e := by
  classical
  have hex (z : core) : ∃ e : Fin k, z.val ∈ S.edgeRecord e := by
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (hCore z.property)
    exact ⟨e, he⟩
  refine ⟨fun z => Classical.choose (hex z), ?_⟩
  intro z
  have hmem := Classical.choose_spec (hex z)
  refine ⟨hmem, ?_⟩
  intro e he
  apply edgeRecord_unique_off_center S z.val _ hmem he
  intro hz
  exact hCenter (hz ▸ z.property)

/-- Pigeonhole selection of `k` distinct indices with the same core labeling. -/
theorem common_label_selection {I : Type w} (hk : 0 < k) (core : Finset (V ⊕ C))
    (r : ℕ) (hCore : core.card ≤ r) (W : Finset I) (label : I → core → Fin k)
    (hSize : k ^ (r + 1) ≤ W.card) :
    ∃ f : core → Fin k, ∃ e : Fin k ↪ I, ∀ i, e i ∈ W ∧ label (e i) = f := by
  classical
  let : NeZero k := ⟨by omega⟩
  have hCount : (Finset.univ : Finset (core → Fin k)).card = k ^ core.card := by
    simp [Fintype.card_pi]
  have hEnough : (Finset.univ : Finset (core → Fin k)).card * k ≤ W.card := by
    rw [hCount]
    calc
      k ^ core.card * k ≤ k ^ r * k :=
        Nat.mul_le_mul_right k (pow_le_pow_right' (by omega : 1 ≤ k) hCore)
      _ = k ^ (r + 1) := (pow_succ k r).symm
      _ ≤ W.card := hSize
  obtain ⟨f, _, hf⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := W) (t := Finset.univ) (f := label)
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hEnough
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin k)
    (by simpa only [Fintype.card_fin] using hf)
  refine ⟨f, e, ?_⟩
  intro i
  exact Finset.mem_filter.mp (he (Set.mem_range_self i))

/-- A sufficiently large sunflower of stars with distinct centers gives the required matching. -/
theorem matching_of_sunflower_stars {I : Type w} [Fintype I] (hk : 0 < k)
    (stars : I → RainbowStar G k) (hCenters : Function.Injective (fun i => (stars i).center))
    (core : Finset (V ⊕ C)) (hCore : ∀ i, core ⊆ (stars i).record)
    (hInter : ∀ i j, i ≠ j → (stars i).record ∩ (stars j).record ⊆ core)
    (hSize : k ^ (2 * k + 2) + k + 1 ≤ Fintype.card I) :
    Nonempty (RainbowMatching G k) := by
  classical
  have hI : 0 < Fintype.card I := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hI
  obtain ⟨hCoreSize, hCoreVertices⟩ := core_card_bounds hk (stars i₀) core (hCore i₀)
  let good := Finset.univ.filter (fun i => Sum.inl (stars i).center ∉ core)
  have hDiscard := card_discard_core_centers Finset.univ stars hCenters.injOn core
  have hGood : k ^ (2 * k + 2) ≤ good.card := by
    dsimp only [good]
    simp only [Finset.card_univ] at hDiscard
    omega
  let label (i : I) : core → Fin k :=
    if hi : Sum.inl (stars i).center ∉ core then
      Classical.choose (exists_core_label (stars i) core (hCore i) hi)
    else fun _ => ⟨0, hk⟩
  have hLabel (i : I) (hi : i ∈ good) (z : core) (e : Fin k)
      (he : z.val ∈ (stars i).edgeRecord e) : label i z = e := by
    have hci := (Finset.mem_filter.mp hi).2
    simp only [label, dite_eq_left hci]
    exact (Classical.choose_spec (exists_core_label (stars i) core (hCore i) hci) z).2 e he
  obtain ⟨f, emb, hemb⟩ := common_label_selection hk core (2 * k + 1) hCoreSize good label
    (by simpa only [Nat.add_assoc] using hGood)
  let totalLabel (z : V ⊕ C) : Fin k := if hz : z ∈ core then f ⟨z, hz⟩ else ⟨0, hk⟩
  apply rainbowMatching_of_aligned_sunflower (fun i => stars (emb i)) core totalLabel
  · intro i j hij
    exact hInter (emb i) (emb j) (fun heq => hij (emb.injective heq))
  · intro i e z hz he
    simp only [totalLabel, dite_eq_left hz]
    rw [← congrFun (hemb i).2 ⟨z, hz⟩]
    exact hLabel (emb i) (hemb i).1 ⟨z, hz⟩ e he

/-- Choose one original star for each record of an indexed sunflower. -/
theorem select_sunflower_stars {I : Type w} [Fintype I] (hk : 0 < k) (b : ℕ)
    (stars : I → RainbowStar G k)
    (hMany : FiniteSunflower.bound (2 * k + 1) b <
      (Finset.univ.image (fun i => (stars i).record)).card) :
    ∃ selected : Fin b → I, Function.Injective selected ∧
      ∃ core : Finset (V ⊕ C), (∀ i, core ⊆ (stars (selected i)).record) ∧
        ∀ i j, i ≠ j → (stars (selected i)).record ∩ (stars (selected j)).record = core := by
  classical
  let F := Finset.univ.image (fun i => (stars i).record)
  have hUniform : ∀ A ∈ F, A.card = 2 * k + 1 := by
    intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    exact (stars i).card_record hk
  obtain ⟨S, hSF, hScard, core, hSun⟩ :=
    FiniteSunflower.exists_sunflower (2 * k + 1) b F hUniform hMany
  obtain ⟨records, hRecords⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin b)
    (by simpa only [Fintype.card_fin] using hScard.ge)
  have hpre (i : Fin b) : ∃ j : I, (stars j).record = records i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hSF (hRecords (Set.mem_range_self i)))
    exact ⟨j, hj⟩
  let selected (i : Fin b) := Classical.choose (hpre i)
  have hselected (i : Fin b) : (stars (selected i)).record = records i :=
    Classical.choose_spec (hpre i)
  refine ⟨selected, ?_, core, ?_, ?_⟩
  · intro i j hij
    apply records.injective
    calc
      records i = (stars (selected i)).record := (hselected i).symm
      _ = (stars (selected j)).record := congrArg (fun t => (stars t).record) hij
      _ = records j := hselected j
  · intro i
    rw [hselected i]
    exact hSun.1 (records i) (hRecords (Set.mem_range_self i))
  · intro i j hij
    rw [hselected i, hselected j]
    exact hSun.2 (records i) (hRecords (Set.mem_range_self i))
      (records j) (hRecords (Set.mem_range_self j)) (fun h => hij (records.injective h))

/-- Number of sunflower petals used in the manuscript. -/
def petalCount (k : ℕ) : ℕ := k ^ (2 * k + 2) + k + 1

/-- An explicit uniform threshold for the rainbow matching lemma. -/
def matchingThreshold (k : ℕ) : ℕ :=
  (k + 1) * (FiniteSunflower.bound (2 * k + 1) (petalCount k) + 1)

theorem matchingThreshold_pos (k : ℕ) : 0 < matchingThreshold k := by
  exact Nat.mul_pos (by omega) (by omega)

theorem matching_of_many_stars {I : Type w} [Fintype I] (hk : 0 < k)
    (stars : I → RainbowStar G k) (hCenters : Function.Injective (fun i => (stars i).center))
    (hSize : matchingThreshold k ≤ Fintype.card I) : Nonempty (RainbowMatching G k) := by
  classical
  have hCount := many_distinct_records hk Finset.univ stars hCenters.injOn
  simp only [Finset.card_univ] at hCount
  have hMany : FiniteSunflower.bound (2 * k + 1) (petalCount k) <
      (Finset.univ.image (fun i => (stars i).record)).card := by
    by_contra h
    have hle := Nat.mul_le_mul_left (k + 1) (Nat.le_of_not_gt h)
    have hbad := hSize.trans (hCount.trans hle)
    simp only [matchingThreshold, Nat.mul_add, Nat.mul_one] at hbad
    omega
  obtain ⟨selected, hSelected, core, hCore, hInter⟩ :=
    select_sunflower_stars hk (petalCount k) stars hMany
  exact matching_of_sunflower_stars hk (fun i => stars (selected i))
    (hCenters.comp hSelected) core hCore
    (fun i j hij => (hInter i j hij).le) (by rw [Fintype.card_fin]; exact le_rfl)

/-- The full rainbow matching lemma, for arbitrary finite vertex types and arbitrary color types. -/
theorem rainbow_matching_of_many_high_degree [Fintype V] (hk : 0 < k)
    (hSize : matchingThreshold k ≤
      (Finset.univ.filter (fun x : V => k ≤ G.colourDegree x)).card) :
    Nonempty (RainbowMatching G k) := by
  classical
  let W := Finset.univ.filter (fun x : V => k ≤ G.colourDegree x)
  have hex (v : W) : ∃ S : RainbowStar G k, S.center = v.val :=
    exists_rainbowStar G v.val k (Finset.mem_filter.mp v.property).2
  let stars (v : W) := Classical.choose (hex v)
  have hCenter (v : W) : (stars v).center = v.val := Classical.choose_spec (hex v)
  have hCenters : Function.Injective (fun v => (stars v).center) := by
    intro v w heq
    apply Subtype.ext
    simpa only [hCenter] using heq
  apply matching_of_many_stars hk stars hCenters
  simpa only [Fintype.card_coe] using hSize

end MatchingProof

/-- Manuscript `lem:rainbow-matching`, proving the original target without extra hypotheses. -/
theorem rainbowMatchingGoal : Unformalized.RainbowMatchingGoal.{u, v} := by
  intro k hk
  refine ⟨MatchingProof.matchingThreshold k, MatchingProof.matchingThreshold_pos k, ?_⟩
  intro V C _ _ _ G hSize
  exact MatchingProof.rainbow_matching_of_many_high_degree (G := G) (by omega) hSize

end PrescribedRainbowCycles
