module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Tauto
/-! PALOMAR MODULE ROLE: Finite sunflower lemma. -/

@[expose] public section

set_option autoImplicit false

universe u

namespace PrescribedRainbowCycles.FiniteSunflower

variable {α : Type u} [DecidableEq α]

def PairwiseDisjoint (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B

/-- A finite sunflower, including containment of the core in each member. -/
def IsSunflower (F : Finset (Finset α)) (core : Finset α) : Prop :=
  (∀ A ∈ F, core ⊆ A) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B = core

/-- A maximal disjoint subfamily either supplies `b` members or gives a small transversal. -/
theorem disjoint_or_small_cover (F : Finset (Finset α)) (a b : ℕ)
    (ha : ∀ A ∈ F, A.card = a) (haPos : 0 < a) :
    (∃ M ⊆ F, M.card = b ∧ PairwiseDisjoint M) ∨
      ∃ U : Finset α, U.card ≤ a * b ∧ ∀ A ∈ F, ∃ x ∈ A, x ∈ U := by
  classical
  let D := F.powerset.filter PairwiseDisjoint
  have hD : D.Nonempty := ⟨∅, by simp [D, PairwiseDisjoint]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image D Finset.card hD
  obtain ⟨hMF, hMD⟩ : M ⊆ F ∧ PairwiseDisjoint M := by
    simpa [D] using hM
  by_cases hlarge : b ≤ M.card
  · obtain ⟨N, hNM, hN⟩ := Finset.exists_subset_card_eq hlarge
    exact Or.inl ⟨N, hNM.trans hMF, hN,
      fun A hA B hB hne => hMD A (hNM hA) B (hNM hB) hne⟩
  · right
    refine ⟨M.biUnion id, ?_, ?_⟩
    · calc
        (M.biUnion id).card ≤ M.card * a :=
          Finset.card_biUnion_le_card_mul M id a (fun A hA => (ha A (hMF hA)).le)
        _ ≤ b * a := Nat.mul_le_mul_right a (by omega)
        _ = a * b := Nat.mul_comm _ _
    · intro A hAF
      by_contra hhit
      have hdis (B : Finset α) (hB : B ∈ M) : Disjoint A B := by
        apply Finset.disjoint_left.mpr
        intro x hxA hxB
        exact hhit ⟨x, hxA, Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩⟩
      have hAM : A ∉ M := by
        intro hAM
        have hself := hdis A hAM
        have hzero : A = ∅ := disjoint_self.mp hself
        have := ha A hAF
        simp only [hzero, Finset.card_empty] at this
        omega
      have hins : insert A M ∈ D := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAF hMF), ?_⟩
        intro B hB C hC hne
        rcases Finset.mem_insert.mp hB with rfl | hBM
        · rcases Finset.mem_insert.mp hC with rfl | hCM
          · exact (hne rfl).elim
          · exact hdis C hCM
        · rcases Finset.mem_insert.mp hC with rfl | hCM
          · exact (hdis B hBM).symm
          · exact hMD B hBM C hCM hne
      have hbound := hmax _ hins
      rw [Finset.card_insert_of_notMem hAM] at hbound
      omega

/-- A small transversal forces some element to occur in many family members. -/
theorem exists_frequent_element (F : Finset (Finset α)) (U : Finset α) (t : ℕ)
    (hHit : ∀ A ∈ F, ∃ x ∈ A, x ∈ U) (hSize : U.card * t < F.card) :
    ∃ x ∈ U, t < (F.filter (fun A => x ∈ A)).card := by
  classical
  by_contra h
  have hle (x : α) (hx : x ∈ U) : (F.filter (fun A => x ∈ A)).card ≤ t := by
    by_contra hlt
    exact h ⟨x, hx, by omega⟩
  have hcover : F ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
    intro A hA
    obtain ⟨x, hxA, hxU⟩ := hHit A hA
    exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
  have hbound := (Finset.card_le_card hcover).trans
    (Finset.card_biUnion_le_card_mul U _ t hle)
  omega

theorem sunflower_insert (F : Finset (Finset α)) (core : Finset α) (x : α)
    (hF : IsSunflower F core) :
    IsSunflower (F.image (insert x)) (insert x core) := by
  classical
  constructor
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.insert_subset_insert x (hF.1 B hB)
  · intro A hA B hB hne
    obtain ⟨A, hAF, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp hB
    have hAB : A ≠ B := fun h => hne (congrArg (insert x) h)
    ext z
    have hz := Finset.ext_iff.mp (hF.2 A hAF B hBF hAB) z
    simp only [Finset.mem_inter, Finset.mem_insert] at hz ⊢
    tauto

/-- A deliberately coarse, explicit Erdős–Rado recurrence. -/
def bound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | a + 1, b => (a + 1) * b * bound a b

/-- More than `bound a b` distinct `a`-element sets contain a `b`-member sunflower. -/
theorem exists_sunflower (a b : ℕ) (F : Finset (Finset α))
    (hUniform : ∀ A ∈ F, A.card = a) (hLarge : bound a b < F.card) :
    ∃ S ⊆ F, S.card = b ∧ ∃ core, IsSunflower S core := by
  classical
  induction a generalizing F with
  | zero =>
    have hsub : F ⊆ {∅} := by
      intro A hA
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (hUniform A hA))
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    simp only [bound] at hLarge
    omega
  | succ a ih =>
    obtain hDis | ⟨U, hU, hHit⟩ := disjoint_or_small_cover F (a + 1) b hUniform (by omega)
    · obtain ⟨S, hSF, hS, hD⟩ := hDis
      refine ⟨S, hSF, hS, ∅, (fun _ _ => Finset.empty_subset _), ?_⟩
      intro A hA B hB hne
      exact Finset.disjoint_iff_inter_eq_empty.mp (hD A hA B hB hne)
    · have hSize : U.card * bound a b < F.card :=
        lt_of_le_of_lt (Nat.mul_le_mul_right (bound a b) hU) hLarge
      obtain ⟨x, _, hx⟩ := exists_frequent_element F U (bound a b) hHit hSize
      let T := F.filter (fun A => x ∈ A)
      let E := T.image (fun A => A.erase x)
      have hT (A : Finset α) (hA : A ∈ T) : A ∈ F ∧ x ∈ A := Finset.mem_filter.mp hA
      have hInject : Set.InjOn (fun A : Finset α => A.erase x) T := by
        intro A hA B hB heq
        have hinsert := congrArg (insert x) heq
        simpa only [Finset.insert_erase (hT A hA).2,
          Finset.insert_erase (hT B hB).2] using hinsert
      have hEcard : E.card = T.card := Finset.card_image_iff.mpr hInject
      have hEU : ∀ A ∈ E, A.card = a := by
        intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        rw [Finset.card_erase_of_mem (hT B hB).2, hUniform B (hT B hB).1]
        omega
      have hELarge : bound a b < E.card := by rw [hEcard]; exact hx
      obtain ⟨S, hSE, hScard, core, hSun⟩ := ih E hEU hELarge
      have hNot (A : Finset α) (hA : A ∈ S) : x ∉ A := by
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp (hSE hA)
        exact Finset.notMem_erase x B
      refine ⟨S.image (insert x), ?_, ?_, insert x core, sunflower_insert S core x hSun⟩
      · intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp (hSE hB)
        rw [Finset.insert_erase (hT D hD).2]
        exact (hT D hD).1
      · calc
          (S.image (insert x)).card = S.card := Finset.card_image_iff.mpr (by
            intro A hA B hB heq
            have herase := congrArg (fun D : Finset α => D.erase x) heq
            simpa [hNot A hA, hNot B hB] using herase)
          _ = b := hScard

end PrescribedRainbowCycles.FiniteSunflower
