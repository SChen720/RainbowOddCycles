module

public import PrescribedRainbowCycles.TriangleStability
public import Mathlib.Algebra.BigOperators.Ring.Finset
/-! PALOMAR MODULE ROLE: Rainbow triangle packing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

namespace PrescribedRainbowCycles
namespace TriangleProof

variable {V : Type u} {C : Type v}

/-- Deleting entries from a coloured finite set cannot increase the number
    of entries minus the number of distinct colours. -/
theorem colour_defect_mono {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) {S T : Finset α} (hTS : T ⊆ S) :
    T.card - (T.image f).card ≤ S.card - (S.image f).card := by
  have hcover : S.image f ⊆ T.image f ∪ (S \ T).image f := by
    rw [← Finset.image_union, Finset.union_sdiff_of_subset hTS]
  have hc := Finset.card_le_card hcover
  have hu := Finset.card_union_le (T.image f) ((S \ T).image f)
  have hi := Finset.card_image_le (s := S \ T) (f := f)
  have hiT := Finset.card_image_le (s := T) (f := f)
  have he := Finset.card_sdiff_add_card_eq_card hTS
  omega

/-- At most twice the colour defect many entries have a repeated colour. -/
theorem repeated_colour_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    (S.filter (fun x => 1 < (S.filter (fun y => f y = f x)).card)).card ≤
      2 * (S.card - (S.image f).card) := by
  classical
  let R := S.filter (fun x => 1 < (S.filter (fun y => f y = f x)).card)
  have hf (c : β) (hc : c ∈ S.image f) :
      (R.filter (fun x => f x = c)).card + 2 ≤
        2 * (S.filter (fun x => f x = c)).card := by
    have hpos : 0 < (S.filter (fun x => f x = c)).card := by
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hc
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩⟩
    by_cases hbig : 1 < (S.filter (fun x => f x = c)).card
    · have hle : (R.filter (fun x => f x = c)).card ≤
          (S.filter (fun x => f x = c)).card := by
        apply Finset.card_le_card
        intro x hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
          (Finset.mem_filter.mp hx).2⟩
      omega
    · have he : R.filter (fun x => f x = c) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxR, hxc⟩ := Finset.mem_filter.mp hx
        have hx' := (Finset.mem_filter.mp hxR).2
        rw [hxc] at hx'
        exact hbig hx'
      rw [he, Finset.card_empty]
      omega
  have hR := Finset.card_eq_sum_card_fiberwise (s := R) (t := S.image f) (f := f)
    (fun x hx => Finset.mem_image_of_mem f (Finset.mem_filter.mp hx).1)
  have hS := Finset.card_eq_sum_card_image f S
  have hsum := Finset.sum_le_sum hf
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← Finset.mul_sum, ← hR, ← hS] at hsum
  have hle := Finset.card_image_le (s := S) (f := f)
  change R.card ≤ _
  omega

/-- Injective colour choices lose at most one entry per forbidden colour. -/
theorem card_forbidden_of_injOn {α β : Type*} [DecidableEq β]
    (S : Finset α) (P : Finset β) (f : α → β) (hi : Set.InjOn f S) :
    (S.filter (fun x => f x ∈ P)).card ≤ P.card := by
  classical
  rw [← Finset.card_image_of_injOn (hi.mono (Finset.filter_subset _ _))]
  apply Finset.card_le_card
  rintro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact (Finset.mem_filter.mp hx).2

/-- The double count used to bound the number of vertices incident with a
    bad edge from a per-column bound on repeated selected colours. -/
theorem incidence_bound {α β : Type*} (A : Finset α) (B : Finset β)
    (r : α → β → Prop) (a b : ℕ)
    (hrows : ∀ x ∈ A, a ≤ (B.filter (r x)).card)
    (hcols : ∀ y ∈ B, (A.filter (fun x => r x y)).card ≤ b) :
    A.card * a ≤ B.card * b := by
  classical
  have h₁ := Finset.sum_le_sum hrows
  have h₂ := Finset.sum_le_sum hcols
  have he : (∑ x ∈ A, (B.filter (r x)).card) =
      ∑ y ∈ B, (A.filter (fun x => r x y)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  simpa using h₁.trans (he.le.trans h₂)

/-- A candidate remains after avoiding used vertices and forbidden colours
    in two injectively coloured stars. -/
theorem exists_avoiding_two_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S U : Finset α) (P : Finset β) (f g : α → β)
    (hf : Set.InjOn f S) (hg : Set.InjOn g S)
    (hsize : U.card + 2 * P.card < S.card) :
    ∃ x ∈ S, x ∉ U ∧ f x ∉ P ∧ g x ∉ P := by
  classical
  let F := S.filter (fun x => f x ∈ P)
  let H := S.filter (fun x => g x ∈ P)
  have hcF := card_forbidden_of_injOn S P f hf
  have hcH := card_forbidden_of_injOn S P g hg
  by_contra hn
  have hs : S ⊆ U ∪ F ∪ H := by
    intro x hx
    by_cases hu : x ∈ U
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)
    by_cases hfP : f x ∈ P
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hfP⟩))
    have hgP : g x ∈ P := by
      by_contra hgP
      exact hn ⟨x,hx,hu,hfP,hgP⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hgP⟩)
  have h₁ := Finset.card_le_card hs
  have h₂ := Finset.card_union_le (U ∪ F) H
  have h₃ := Finset.card_union_le U F
  change F.card ≤ P.card at hcF
  change H.card ≤ P.card at hcH
  omega

/-- On a common two-star neighbourhood, all but the rainbow completions and
    at most two vertices have equal spoke colours. This is the bad-edge count. -/
theorem bad_edge_coincidences [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) {x y : V} (hxy : G.adj x y) (S : Finset V)
    (hadj : ∀ b ∈ S, G.adj x b ∧ G.adj y b)
    (hx : Set.InjOn (G.colour x) S) (hy : Set.InjOn (G.colour y) S) :
    S.card ≤ (S.filter (IsRainbowTriangle G x y)).card +
      (S.filter (fun b => G.colour x b = G.colour y b)).card + 2 := by
  classical
  let Q := S.filter (IsRainbowTriangle G x y)
  let E := S.filter (fun b => G.colour x b = G.colour y b)
  let F := S.filter (fun b => G.colour x b ∈ ({G.colour x y} : Finset C))
  let H := S.filter (fun b => G.colour y b ∈ ({G.colour x y} : Finset C))
  have hF : F.card ≤ 1 := by simpa [F] using card_forbidden_of_injOn S {G.colour x y} (G.colour x) hx
  have hH : H.card ≤ 1 := by simpa [H] using card_forbidden_of_injOn S {G.colour x y} (G.colour y) hy
  have hs : S ⊆ Q ∪ E ∪ F ∪ H := by
    intro b hb
    by_cases hE : G.colour x b = G.colour y b
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hb,hE⟩)))
    by_cases hF : G.colour x b = G.colour x y
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [F,hb,hF]))
    by_cases hH : G.colour y b = G.colour x y
    · exact Finset.mem_union_right _ (by simp [H,hb,hH])
    have ht : IsRainbowTriangle G x y b := ⟨hxy,(hadj b hb).2,
      G.adj_symm (hadj b hb).1, Ne.symm hH,
      by simpa only [G.colour_symm (G.adj_symm (hadj b hb).1)] using Ne.symm hE,
      by simpa only [G.colour_symm (G.adj_symm (hadj b hb).1)] using Ne.symm hF⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hb,ht⟩)))
  have h₁ := Finset.card_le_card hs
  have h₂ := Finset.card_union_le (Q ∪ E ∪ F) H
  have h₃ := Finset.card_union_le (Q ∪ E) F
  have h₄ := Finset.card_union_le Q E
  change S.card ≤ Q.card + E.card + 2
  omega

/-- Greedy simultaneous selection for `k` good matching edges. Each family
    has `7k` choices and two injective colour maps. The chosen third vertices
    are distinct, their added palettes disjoint, and all base colours avoided. -/
theorem select_good_completions [DecidableEq V] [DecidableEq C] {k : ℕ}
    (hk : 0 < k) (S : Fin k → Finset V) (f g : Fin k → V → C)
    (base : Fin k → C) (hsize : ∀ i, 7 * k ≤ (S i).card)
    (hf : ∀ i, Set.InjOn (f i) (S i)) (hg : ∀ i, Set.InjOn (g i) (S i)) :
    ∃ b : Fin k → V,
      (∀ i, b i ∈ S i ∧ f i (b i) ∉ Finset.univ.image base ∧
        g i (b i) ∉ Finset.univ.image base) ∧
      (∀ i j, i ≠ j → b i ≠ b j ∧
        Disjoint ({f i (b i), g i (b i)} : Finset C) {f j (b j), g j (b j)}) := by
  classical
  obtain ⟨v, _⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 7*k) (hsize ⟨0,hk⟩))
  let B := Finset.univ.image base
  have hB : B.card ≤ k := by
    simpa [B] using (Finset.card_image_le (s := Finset.univ) (f := base))
  have hselect (I : Finset (Fin k)) : ∃ b : Fin k → V,
      (∀ i ∈ I, b i ∈ S i ∧ f i (b i) ∉ B ∧ g i (b i) ∉ B) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → b i ≠ b j ∧
        Disjoint ({f i (b i), g i (b i)} : Finset C) {f j (b j), g j (b j)}) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => v, by simp, by simp⟩
    | @insert i I hi ih =>
      obtain ⟨b, hb, hpair⟩ := ih
      let U := I.image b
      let P := B ∪ I.biUnion (fun j => {f j (b j), g j (b j)})
      have hU : U.card ≤ I.card := Finset.card_image_le
      have hP : P.card ≤ k + 2 * I.card := by
        have h₁ := Finset.card_union_le B (I.biUnion (fun j => {f j (b j), g j (b j)}))
        have h₂ := Finset.card_biUnion_le_card_mul I
          (fun j => ({f j (b j), g j (b j)} : Finset C)) 2 (fun j _ => (Finset.card_insert_le _ _).trans (by simp))
        dsimp [P]
        omega
      have hI : I.card < k := by
        have h := Finset.card_le_univ (insert i I)
        rw [Finset.card_insert_of_notMem hi, Fintype.card_fin] at h
        omega
      obtain ⟨x, hxS, hxU, hxf, hxg⟩ := exists_avoiding_two_injective
        (S i) U P (f i) (g i) (hf i) (hg i) (by have h := hsize i; omega)
      have hxB : f i x ∉ B ∧ g i x ∉ B :=
        ⟨fun h => hxf (Finset.mem_union_left _ h), fun h => hxg (Finset.mem_union_left _ h)⟩
      have hnew (j : Fin k) (hj : j ∈ I) : x ≠ b j ∧
          Disjoint ({f i x, g i x} : Finset C) {f j (b j), g j (b j)} := by
        refine ⟨fun he => hxU (he ▸ Finset.mem_image_of_mem b hj), ?_⟩
        apply Finset.disjoint_left.mpr
        intro c hc hd
        have hcP : c ∈ P := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j,hj,hd⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact hxf hcP
        · exact hxg hcP
      refine ⟨Function.update b i x, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using And.intro hxS hxB
        · have hji : j ≠ i := fun he => hi (he ▸ hj)
          simpa only [Function.update_of_ne hji] using hb j hj
      · intro j hj l hl hjl
        rcases Finset.mem_insert.mp hj with rfl | hjI
        · have hlI : l ∈ I := (Finset.mem_insert.mp hl).resolve_left (Ne.symm hjl)
          simpa only [Function.update_self, Function.update_of_ne (Ne.symm hjl)] using hnew l hlI
        rcases Finset.mem_insert.mp hl with rfl | hlI
        · have hh := hnew j hjI
          simpa only [Function.update_self, Function.update_of_ne hjl] using
            And.intro (Ne.symm hh.1) hh.2.symm
        · have hji : j ≠ i := fun he => hi (he ▸ hjI)
          have hli : l ≠ i := fun he => hi (he ▸ hlI)
          simpa only [Function.update_of_ne hji, Function.update_of_ne hli] using hpair j hjI l hlI hjl
  obtain ⟨b,hb,hp⟩ := hselect Finset.univ
  exact ⟨b, fun i => hb i (Finset.mem_univ _),
    fun i j h => hp i (Finset.mem_univ _) j (Finset.mem_univ _) h⟩

/-- The concrete triangle constructor has exactly its three named vertices. -/
theorem triangleCycle_vertices [DecidableEq V] (G : ColouredGraph V C)
    {x y z : V} (h : IsRainbowTriangle G x y z) :
    (triangleCycle G h).vertices = {x,y,z} := by
  have he : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  simp [RainbowCycle.vertices, triangleCycle, he]

/-- The concrete triangle palette consists of its base and two spoke colours. -/
theorem triangleCycle_colours [DecidableEq C] (G : ColouredGraph V C)
    {x y z : V} (h : IsRainbowTriangle G x y z) :
    (triangleCycle G h).colours = {G.colour x y, G.colour x z, G.colour y z} := by
  have he : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  have hf : (fun i => G.colour ((triangleCycle G h).vertex i)
      ((triangleCycle G h).vertex (finRotate 3 i))) =
        ![G.colour x y, G.colour y z, G.colour z x] := by
    funext i; fin_cases i <;> rfl
  simp only [RainbowCycle.colours, hf, he, Finset.image_insert, Finset.image_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [G.colour_symm h.2.2.1]
  ext c; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Complete a rainbow matching of good edges to a genuine globally rainbow
    triangle packing. Candidate vertices lie outside every matching endpoint. -/
theorem packing_of_good_matching [DecidableEq V] [DecidableEq C]
    {G : ColouredGraph V C} {k : ℕ} (hk : 0 < k) (M : RainbowMatching G k)
    (S : Fin k → Finset V) (hsize : ∀ i, 7*k ≤ (S i).card)
    (htri : ∀ i b, b ∈ S i → IsRainbowTriangle G (M.left i) (M.right i) b)
    (hout : ∀ i b, b ∈ S i → ∀ j, b ∉ ({M.left j, M.right j} : Finset V))
    (hl : ∀ i, Set.InjOn (G.colour (M.left i)) (S i))
    (hr : ∀ i, Set.InjOn (G.colour (M.right i)) (S i)) :
    ∃ P : Packing G (fun _ : Fin k => 3), P.globallyRainbow := by
  classical
  obtain ⟨b,hb,hpair⟩ := select_good_completions hk S
    (fun i => G.colour (M.left i)) (fun i => G.colour (M.right i))
    (fun i => G.colour (M.left i) (M.right i)) hsize hl hr
  let cycles (i : Fin k) := triangleCycle G (htri i (b i) (hb i).1)
  have hv (i : Fin k) : (cycles i).vertices = {M.left i,M.right i} ∪ {b i} := by
    rw [triangleCycle_vertices]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hdis (i j : Fin k) (hij : i ≠ j) : Disjoint (cycles i).vertices (cycles j).vertices := by
    rw [hv, hv, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨M.disjoint i j hij, by simpa using hout j (b j) (hb j).1 i⟩,
      ⟨by simpa using hout i (b i) (hb i).1 j, by simpa using (hpair i j hij).1⟩⟩
  refine ⟨⟨cycles,hdis⟩, ?_⟩
  intro i j hij
  change Disjoint (cycles i).colours (cycles j).colours
  rw [triangleCycle_colours, triangleCycle_colours,
    Finset.disjoint_insert_left, Finset.disjoint_insert_right]
  have hbase (l : Fin k) : G.colour (M.left l) (M.right l) ∈
      Finset.univ.image (fun i => G.colour (M.left i) (M.right i)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨?_, ?_, (hpair i j hij).2⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun he => hij (M.colours_injective he), ?_, ?_⟩
    · intro he; exact (hb j).2.1 (he ▸ hbase i)
    · intro he; exact (hb j).2.2 (he ▸ hbase i)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro he; exact (hb i).2.1 (he ▸ hbase j)
    · intro he; exact (hb i).2.2 (he ▸ hbase j)

/-- Reversing the base edge does not change whether its completion is rainbow. -/
theorem rainbow_triangle_swap (G : ColouredGraph V C) (x y z : V) :
    IsRainbowTriangle G x y z ↔ IsRainbowTriangle G y x z := by
  have h (a b d : V) (ht : IsRainbowTriangle G a b d) : IsRainbowTriangle G b a d := by
    rcases ht with ⟨hab,hbd,hda,h₁,h₂,h₃⟩
    refine ⟨G.adj_symm hab, G.adj_symm hda, G.adj_symm hbd, ?_, ?_, ?_⟩
    · simpa only [G.colour_symm (G.adj_symm hab), G.colour_symm (G.adj_symm hda)] using h₃
    · simpa only [G.colour_symm (G.adj_symm hda), G.colour_symm (G.adj_symm hbd)] using Ne.symm h₂
    · simpa only [G.colour_symm (G.adj_symm hab), G.colour_symm (G.adj_symm hbd)] using h₁
  exact ⟨h x y z, h y x z⟩

/-- The allowable third vertices of a good edge for a fixed star system. -/
def goodCandidates [DecidableEq V] (G : ColouredGraph V C)
    (S : V → Finset V) (x y : V) : Finset V :=
  (S x ∩ S y).filter (IsRainbowTriangle G x y)

/-- Good-edge candidates are independent of the orientation of the base. -/
theorem goodCandidates_symm [DecidableEq V] (G : ColouredGraph V C)
    (S : V → Finset V) (x y : V) :
    goodCandidates G S x y = goodCandidates G S y x := by
  ext b
  simp only [goodCandidates, Finset.mem_filter, Finset.mem_inter, rainbow_triangle_swap G x y b]
  tauto

/-- The spanning graph containing precisely the good edges within `X`. -/
def goodGraph [DecidableEq V] (G : ColouredGraph V C) (X : Finset V)
    (S : V → Finset V) (k : ℕ) : ColouredGraph V C where
  adj x y := G.adj x y ∧ x ∈ X ∧ y ∈ X ∧ 7*k ≤ (goodCandidates G S x y).card
  adj_symm := by
    intro x y h
    exact ⟨G.adj_symm h.1,h.2.2.1,h.2.1,by simpa only [goodCandidates_symm G S y x] using h.2.2.2⟩
  adj_irrefl := by intro x h; exact G.adj_irrefl x h.1
  colour := G.colour
  colour_symm := by intro x y h; exact G.colour_symm h.1

/-- Connect the proved rainbow matching lemma to the good-edge completion
    argument. The count hypothesis is on the actual good-edge graph. -/
theorem packing_of_many_good_vertices [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) (X B : Finset V) (S : V → Finset V) {k : ℕ}
    (hk : 0 < k) (hdis : Disjoint X B)
    (hsub : ∀ x ∈ X, S x ⊆ B)
    (hinj : ∀ x ∈ X, Set.InjOn (G.colour x) (S x))
    (hcount : MatchingProof.matchingThreshold k ≤
      (Finset.univ.filter (fun x => k ≤ (goodGraph G X S k).colourDegree x)).card) :
    ∃ P : Packing G (fun _ : Fin k => 3), P.globallyRainbow := by
  classical
  obtain ⟨M⟩ := MatchingProof.rainbow_matching_of_many_high_degree hk hcount
  let N : RainbowMatching G k := {
    left := M.left
    right := M.right
    adjacent := fun i => (M.adjacent i).1
    disjoint := M.disjoint
    colours_injective := M.colours_injective }
  apply packing_of_good_matching hk N (fun i => goodCandidates G S (M.left i) (M.right i))
  · intro i; exact (M.adjacent i).2.2.2
  · intro i b hb; exact (Finset.mem_filter.mp hb).2
  · intro i b hb j
    have hbB := hsub (M.left i) (M.adjacent i).2.1
      (Finset.mem_inter.mp (Finset.mem_filter.mp hb).1).1
    have hbX : b ∉ X := fun h => Finset.disjoint_left.mp hdis h hbB
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun he => hbX (he ▸ (M.adjacent j).2.1),
      fun he => hbX (he ▸ (M.adjacent j).2.2.1)⟩
  · intro i
    exact (hinj (M.left i) (M.adjacent i).2.1).mono
      ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
  · intro i
    exact (hinj (M.right i) (M.adjacent i).2.2.1).mono
      ((Finset.filter_subset _ _).trans Finset.inter_subset_right)

/-- The selected edges incident with a fixed third vertex. -/
def selectedAt [DecidableEq V] (X : Finset V) (S : V → Finset V) (b : V) : Finset V :=
  X.filter (fun x => b ∈ S x)

def repeatedAt [DecidableEq V] [DecidableEq C] (G : ColouredGraph V C) (X : Finset V)
    (S : V → Finset V) (b : V) : Finset V :=
  (selectedAt X S b).filter (fun x =>
    1 < ((selectedAt X S b).filter (fun y => G.colour y b = G.colour x b)).card)

def badVertices [DecidableEq V] (G : ColouredGraph V C) (A X : Finset V)
    (S : V → Finset V) (k : ℕ) : Finset V :=
  A.filter (fun x => ∃ y ∈ X, G.adj x y ∧ (goodCandidates G S x y).card < 7*k)

/-- Quantitative bad-edge counting, with explicit row and column error bounds. -/
theorem badVertices_bound [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) (A X B : Finset V) (S : V → Finset V)
    (k L e D r : ℕ) (hAX : A ⊆ X)
    (hsub : ∀ x ∈ X, S x ⊆ B)
    (hadj : ∀ x ∈ X, ∀ b ∈ S x, G.adj x b)
    (hinj : ∀ x ∈ X, Set.InjOn (G.colour x) (S x))
    (hlarge : ∀ x ∈ X, L ≤ (S x).card)
    (hfull : ∀ x ∈ A, B.card ≤ (S x).card + e)
    (hdefect : ∀ b ∈ B, (selectedAt X S b).card -
      ((selectedAt X S b).image (fun x => G.colour x b)).card ≤ D)
    (hroom : r + e + 7*k + 2 ≤ L) :
    (badVertices G A X S k).card * r ≤ B.card * (2*D) := by
  classical
  apply incidence_bound (badVertices G A X S k) B
    (fun x b => x ∈ repeatedAt G X S b) r (2*D)
  · intro x hx
    obtain ⟨hxA,y,hy,hxy,hbad⟩ := Finset.mem_filter.mp hx
    let I := S x ∩ S y
    let E := I.filter (fun b => G.colour x b = G.colour y b)
    have hxX := hAX hxA
    have hI : L ≤ I.card + e := by
      have h := Finset.card_inter_add_card_union (S x) (S y)
      have hu := Finset.card_le_card (Finset.union_subset (hsub x hxX) (hsub y hy))
      have hl := hlarge y hy
      have hf := hfull x hxA
      change L ≤ (S x ∩ S y).card + e
      omega
    have hE : r ≤ E.card := by
      have h := bad_edge_coincidences G hxy I
        (fun b hb => ⟨hadj x hxX b (Finset.mem_inter.mp hb).1,
          hadj y hy b (Finset.mem_inter.mp hb).2⟩)
        ((hinj x hxX).mono Finset.inter_subset_left)
        ((hinj y hy).mono Finset.inter_subset_right)
      change I.card ≤ (goodCandidates G S x y).card + E.card + 2 at h
      omega
    apply hE.trans
    apply Finset.card_le_card
    intro b hb
    obtain ⟨hbI,hc⟩ := Finset.mem_filter.mp hb
    have hbx := (Finset.mem_inter.mp hbI).1
    have hby := (Finset.mem_inter.mp hbI).2
    simp only [Finset.mem_filter]
    refine ⟨hsub x hxX hbx, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hxX,hbx⟩, ?_⟩
    have hne : x ≠ y := fun he => G.adj_irrefl y (he ▸ hxy)
    have hs : ({x,y} : Finset V) ⊆
        (selectedAt X S b).filter (fun z => G.colour z b = G.colour x b) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simp [selectedAt,hxX,hbx]
      · have hz := Finset.mem_singleton.mp hz
        subst z
        simp [selectedAt,hy,hby,hc]
    have h := Finset.card_le_card hs
    rw [Finset.card_pair hne] at h
    omega
  · intro b hb
    have hs : (badVertices G A X S k).filter (fun x => x ∈ repeatedAt G X S b) ⊆
        repeatedAt G X S b := fun x hx => (Finset.mem_filter.mp hx).2
    convert (Finset.card_le_card hs).trans ((repeated_colour_card_le (selectedAt X S b)
      (fun x => G.colour x b)).trans (Nat.mul_le_mul_left 2 (hdefect b hb))) using 1
    congr 1
    ext x
    simp only [Finset.mem_filter]

/-- A vertex outside the bad set retains its entire internal palette in the
    good-edge graph, not merely a lower bound on its ordinary degree. -/
theorem palette_goodGraph [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) (A X : Finset V) (S : V → Finset V) (k : ℕ)
    (hAX : A ⊆ X) {x : V} (hx : x ∈ A \ badVertices G A X S k) :
    (goodGraph G X S k).paletteTo x Finset.univ = G.paletteTo x X := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨y,_,hy,he⟩ := ((goodGraph G X S k).mem_paletteTo _ _ _).mp hc
    exact (G.mem_paletteTo _ _ _).mpr ⟨y,hy.2.2.1,hy.1,he⟩
  · intro hc
    obtain ⟨y,hy,ha,he⟩ := (G.mem_paletteTo _ _ _).mp hc
    have hxA := (Finset.mem_sdiff.mp hx).1
    have hgood : 7*k ≤ (goodCandidates G S x y).card := by
      by_contra hn
      exact (Finset.mem_sdiff.mp hx).2
        (Finset.mem_filter.mpr ⟨hxA,y,hy,ha,by omega⟩)
    exact ((goodGraph G X S k).mem_paletteTo _ _ _).mpr
      ⟨y,Finset.mem_univ _,⟨ha,hAX hxA,hy,hgood⟩,he⟩

/-- Column colour defect of a selected star system is bounded by the missing
    cross colours on `A`, plus the number of added centres outside `A`. -/
theorem selectedAt_defect_bound [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) (A X : Finset V) (S : V → Finset V) (b : V)
    (hadj : ∀ x ∈ X, b ∈ S x → G.adj x b) :
    (selectedAt X S b).card - ((selectedAt X S b).image (fun x => G.colour x b)).card ≤
      A.card - (G.paletteTo b A).card + (X \ A).card := by
  classical
  let T := selectedAt X S b
  let N := A.filter (G.adj b)
  let f := fun x => G.colour x b
  have hs : T ∩ A ⊆ N := by
    intro x hx
    obtain ⟨hxT,hxA⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxX,hbx⟩ := Finset.mem_filter.mp hxT
    exact Finset.mem_filter.mpr ⟨hxA,G.adj_symm (hadj x hxX hbx)⟩
  have hN : N.image f = G.paletteTo b A := by
    ext c
    constructor
    · intro hc
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hc
      obtain ⟨hxA,hbx⟩ := Finset.mem_filter.mp hx
      exact (G.mem_paletteTo _ _ _).mpr ⟨x,hxA,hbx,(G.colour_symm hbx).trans he⟩
    · intro hc
      obtain ⟨x,hx,hbx,he⟩ := (G.mem_paletteTo _ _ _).mp hc
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hbx⟩,
        (G.colour_symm (G.adj_symm hbx)).trans he⟩
  have hdef := colour_defect_mono f hs
  rw [hN] at hdef
  have hNc := Finset.card_le_card (Finset.filter_subset (G.adj b) A)
  have hTI := Finset.card_le_card (Finset.image_subset_image (f := f) (Finset.inter_subset_left : T ∩ A ⊆ T))
  have hsum := Finset.card_sdiff_add_card_inter T A
  have hTc : (T \ A).card ≤ (X \ A).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1,
      (Finset.mem_sdiff.mp hx).2⟩
  have hi := Finset.card_image_le (s := T ∩ A) (f := f)
  change T.card - (T.image f).card ≤ _
  change N.card ≤ A.card at hNc
  omega

/-- A quantitative sufficient partition criterion for the full packing.
    Every structural and numerical hypothesis is explicit; this is an
    intermediate theorem, not a replacement of GlobalTrianglePackingGoal. -/
theorem packing_of_partition [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) (A X B : Finset V) {k : ℕ} (hk : 0 < k)
    (e z L r : ℕ) (hAX : A ⊆ X) (hXB : Disjoint X B)
    (hinside : ∀ x ∈ X, k ≤ (G.paletteTo x X).card)
    (hrow : ∀ x ∈ X, L ≤ (G.paletteTo x B).card)
    (hAB : ∀ a ∈ A, B.card ≤ (G.paletteTo a B).card + e)
    (hBA : ∀ b ∈ B, A.card ≤ (G.paletteTo b A).card + e)
    (hextra : (X \ A).card ≤ z)
    (hroom : r + e + 7*k + 2 ≤ L)
    (hA : MatchingProof.matchingThreshold k ≤ A.card)
    (hnum : B.card * (2*(e+z)) < (A.card - MatchingProof.matchingThreshold k + 1)*r) :
    ∃ P : Packing G (fun _ : Fin k => 3), P.globallyRainbow := by
  classical
  choose S hS using fun x : V => exists_palette_representatives G x B
  have hsub (x : V) (_hx : x ∈ X) : S x ⊆ B := (hS x).1
  have hadj (x : V) (_hx : x ∈ X) : ∀ b ∈ S x, G.adj x b := (hS x).2.1
  have hinj (x : V) (_hx : x ∈ X) : Set.InjOn (G.colour x) (S x) := (hS x).2.2.1
  have hsize (x : V) : (S x).card = (G.paletteTo x B).card := (hS x).2.2.2
  have hdefect (b : V) (hb : b ∈ B) : (selectedAt X S b).card -
      ((selectedAt X S b).image (fun x => G.colour x b)).card ≤ e+z := by
    have h := selectedAt_defect_bound G A X S b (fun x hx hbx => hadj x hx b hbx)
    have hcol := hBA b hb
    omega
  have hbad := badVertices_bound G A X B S k L e (e+z) r hAX hsub hadj hinj
    (fun x hx => by rw [hsize]; exact hrow x hx)
    (fun x hx => by rw [hsize]; exact hAB x hx) hdefect hroom
  have hcard : MatchingProof.matchingThreshold k ≤ (A \ badVertices G A X S k).card := by
    have hsum := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun x => ∃ y ∈ X, G.adj x y ∧
        (goodCandidates G S x y).card < 7*k) A)
    have hbadsmall : (badVertices G A X S k).card ≤ A.card - MatchingProof.matchingThreshold k := by
      by_contra hn
      have hle : A.card - MatchingProof.matchingThreshold k + 1 ≤
          (badVertices G A X S k).card := by omega
      have hh := Nat.mul_le_mul_right r hle
      omega
    change (A \ badVertices G A X S k).card + (badVertices G A X S k).card = A.card at hsum
    omega
  apply packing_of_many_good_vertices G X B S hk hXB hsub hinj
  apply hcard.trans
  apply Finset.card_le_card
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change k ≤ ((goodGraph G X S k).paletteTo x Finset.univ).card
  rw [palette_goodGraph G A X S k hAX hx]
  exact hinside x (hAX (Finset.mem_sdiff.mp hx).1)

/-- A sufficiently accurate near-bipartite pair already forces the desired
    globally rainbow triangle packing under the original colour-degree bound. -/
theorem packing_of_stable_pair [Fintype V] [DecidableEq V] [DecidableEq C]
    (G : ColouredGraph V C) (A B : Finset V) {k : ℕ} (hk : 0 < k) (e : ℕ)
    (hmin : G.MinimumColourDegreeAtLeast (Fintype.card V/2+k))
    (hdis : Disjoint A B)
    (hAs : Fintype.card V ≤ 2*A.card+2*e)
    (hBs : Fintype.card V ≤ 2*B.card+2*e)
    (hAB : ∀ a ∈ A, B.card ≤ (G.paletteTo a B).card+e)
    (hBA : ∀ b ∈ B, A.card ≤ (G.paletteTo b A).card+e)
    (herr : 1000*e ≤ Fintype.card V)
    (hlarge : 100000*(MatchingProof.matchingThreshold k+k+1) ≤ Fintype.card V) :
    ∃ P : Packing G (fun _ : Fin k => 3), P.globallyRainbow := by
  classical
  let n := Fintype.card V
  let L := n/5
  let Z := Finset.univ \ (A ∪ B)
  have hZ : Z.card ≤ 2*e := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    rw [Finset.card_univ, Finset.card_union_of_disjoint hdis] at h
    change Z.card+(A.card+B.card)=n at h
    omega
  have hrowA (a : V) (ha : a ∈ A) : L ≤ (G.paletteTo a B).card := by
    have h := hAB a ha
    dsimp [L,n]
    omega
  have hrowB (b : V) (hb : b ∈ B) : L ≤ (G.paletteTo b A).card := by
    have h := hBA b hb
    dsimp [L,n]
    omega
  let X := A ∪ Z.filter (fun z => L ≤ (G.paletteTo z B).card)
  let Y := Finset.univ \ X
  have hAX : A ⊆ X := Finset.subset_union_left
  have hBY : B ⊆ Y := by
    intro b hb
    apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hx
    rcases Finset.mem_union.mp hx with ha | hz
    · exact Finset.disjoint_left.mp hdis ha hb
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2 (Finset.mem_union_right _ hb)
  have hXY : Disjoint X Y := Finset.disjoint_left.mpr
    (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  have hXYc : X.card+Y.card=n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
    rw [Finset.card_univ] at h
    change Y.card+X.card=n at h
    omega
  have hrowX (x : V) (hx : x ∈ X) : L ≤ (G.paletteTo x B).card := by
    rcases Finset.mem_union.mp hx with ha | hz
    · exact hrowA x ha
    · exact (Finset.mem_filter.mp hz).2
  have hrowY (y : V) (hy : y ∈ Y) : L ≤ (G.paletteTo y A).card := by
    by_cases hyB : y ∈ B
    · exact hrowB y hyB
    have hyX := (Finset.mem_sdiff.mp hy).2
    have hyA : y ∉ A := fun h => hyX (hAX h)
    have hyZ : y ∈ Z := by simp [Z,hyA,hyB]
    have hyBsmall : (G.paletteTo y B).card < L := by
      by_contra hn
      exact hyX (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyZ,by omega⟩))
    have hc : G.colourDegree y ≤ (G.paletteTo y (A ∪ B)).card+Z.card := by
      apply colourDegree_le_palette_add_cover
      intro z _
      by_cases hz : z ∈ A ∪ B
      · exact Or.inl hz
      · exact Or.inr (by simp [Z,hz])
    rw [G.paletteTo_union] at hc
    have hp := Finset.card_union_le (G.paletteTo y A) (G.paletteTo y B)
    have hm := hmin y
    dsimp [L,n] at hyBsmall ⊢
    omega
  have hxextra : (X \ A).card ≤ 2*e := by
    apply (Finset.card_le_card (show X \ A ⊆ Z from ?_)).trans hZ
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    exact (Finset.mem_filter.mp ((Finset.mem_union.mp hx'.1).resolve_left hx'.2)).1
  have hyextra : (Y \ B).card ≤ 2*e := by
    apply (Finset.card_le_card (show Y \ B ⊆ Z from ?_)).trans hZ
    intro y hy
    have hy' := Finset.mem_sdiff.mp hy
    have hyX := (Finset.mem_sdiff.mp hy'.1).2
    simp only [Z, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    exact ⟨fun h => hyX (hAX h),hy'.2⟩
  have hfinish (A' B' W : Finset V) (hAW : A' ⊆ W) (hWB : Disjoint W B')
      (hA' : n ≤ 2*A'.card+2*e)
      (hAB' : ∀ a ∈ A', B'.card ≤ (G.paletteTo a B').card+e)
      (hBA' : ∀ b ∈ B', A'.card ≤ (G.paletteTo b A').card+e)
      (hWrow : ∀ w ∈ W, L ≤ (G.paletteTo w B').card)
      (hWextra : (W \ A').card ≤ 2*e) (hWsize : (Finset.univ \ W).card ≤ n/2) :
      ∃ P : Packing G (fun _ : Fin k => 3), P.globallyRainbow := by
    apply packing_of_partition G A' W B' hk e (2*e) L (n/6) hAW hWB
    · intro w hw
      have hc : G.colourDegree w ≤ (G.paletteTo w W).card+(Finset.univ \ W).card := by
        apply colourDegree_le_palette_add_cover
        intro x _
        by_cases hx : x ∈ W
        · exact Or.inl hx
        · exact Or.inr (by simp [hx])
      have hm := hmin w
      change n/2+k ≤ G.colourDegree w at hm
      omega
    · exact hWrow
    · exact hAB'
    · exact hBA'
    · exact hWextra
    · dsimp [L,n]; omega
    · change 100000*(MatchingProof.matchingThreshold k+k+1) ≤ n at hlarge
      change 1000*e ≤ n at herr
      omega
    · have hBn : B'.card ≤ n := Finset.card_le_univ _
      have hnpos : 0 < n := by dsimp [n]; omega
      have hAroom : n ≤ 3*(A'.card-MatchingProof.matchingThreshold k+1) := by
        change 100000*(MatchingProof.matchingThreshold k+k+1) ≤ n at hlarge
        change 1000*e ≤ n at herr
        omega
      have hrroom : n ≤ 7*(n/6) := by dsimp [n]; omega
      have hprod := Nat.mul_le_mul hAroom hrroom
      have hprodE := Nat.mul_le_mul_left n herr
      have hprodB := Nat.mul_le_mul_right (6*e) hBn
      change 1000*e ≤ n at herr
      change n*(1000*e) ≤ n*n at hprodE
      nlinarith
  by_cases hYX : Y.card ≤ X.card
  · apply hfinish A B X hAX (hXY.mono_right hBY) hAs hAB hBA hrowX hxextra
    change Y.card ≤ n/2
    omega
  · apply hfinish B A Y hBY (hXY.symm.mono_right hAX) hBs hBA hAB hrowY hyextra
    have he : Finset.univ \ Y = X := by ext x; simp [Y]
    rw [he]
    omega

end TriangleProof
end PrescribedRainbowCycles
