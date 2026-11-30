module

public import PrescribedRainbowCycles.TrianglePacking
public import Mathlib.Data.Fin.Tuple.Basic
/-! PALOMAR MODULE ROLE: Globally rainbow triangle packing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

namespace PrescribedRainbowCycles
namespace TriangleProof

variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C]
variable {G : ColouredGraph V C} {r : ℕ}

def packingVertices (P : Packing G (fun _ : Fin r => 3)) : Finset V :=
  Finset.univ.biUnion (fun i => (P.cycles i).vertices)
def packingColours (P : Packing G (fun _ : Fin r => 3)) : Finset C :=
  Finset.univ.biUnion (fun i => (P.cycles i).colours)

omit [DecidableEq C] in
/-- A triangle packing occupies at most three vertices per component. -/
theorem packingVertices_card_le (P : Packing G (fun _ : Fin r => 3)) :
    (packingVertices P).card ≤ 3*r := by
  have h := Finset.card_biUnion_le_card_mul Finset.univ
    (fun i => (P.cycles i).vertices) 3 (fun i _ => (P.cycles i).card_vertices.le)
  simpa [packingVertices, Nat.mul_comm] using h

/-- A triangle packing uses at most three colours per component. -/
theorem packingColours_card_le (P : Packing G (fun _ : Fin r => 3)) :
    (packingColours P).card ≤ 3*r := by
  have h := Finset.card_biUnion_le_card_mul Finset.univ
    (fun i => (P.cycles i).colours) 3 (fun i _ => (P.cycles i).card_colours.le)
  simpa [packingColours, Nat.mul_comm] using h

/-- Lift a cycle from the graph after vertex deletion and colour exclusion. -/
def liftDeletedCycle (S : Finset V) (Q : Finset C) {ℓ : ℕ}
    (R : RainbowCycle (G.deleteVerticesAndColours S Q) ℓ) : RainbowCycle G ℓ where
  length_ge_three := R.length_ge_three
  vertex i := (R.vertex i).val
  vertex_injective := fun _ _ he => R.vertex_injective (Subtype.ext he)
  adjacent i := (R.adjacent i).1
  colours_injective := R.colours_injective

/-- The lifted cycle avoids both the deleted vertices and all forbidden colours. -/
theorem liftDeletedCycle_avoids (S : Finset V) (Q : Finset C) {ℓ : ℕ}
    (R : RainbowCycle (G.deleteVerticesAndColours S Q) ℓ) :
    Disjoint (liftDeletedCycle S Q R).vertices S ∧
      Disjoint (liftDeletedCycle S Q R).colours Q := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (R.vertex i).property hS
  · apply Finset.disjoint_left.mpr
    intro c hc hQ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact (R.adjacent i).2 hQ

/-- Prepending a set disjoint from every member preserves pairwise disjointness. -/
theorem disjoint_cons {α : Type*} [DecidableEq α] {n : ℕ}
    (F : Fin n → Finset α) (R : Finset α)
    (hF : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (hR : ∀ i, Disjoint R (F i)) :
    ∀ i j : Fin (n+1), i ≠ j → Disjoint (Fin.cases (motive := fun _ => Finset α) R F i)
      (Fin.cases (motive := fun _ => Finset α) R F j) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => exact hR j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (hR i).symm
    | succ j => exact hF i j (fun he => hij (congrArg Fin.succ he))

/-- A rainbow triangle in the deleted graph extends the original global packing. -/
theorem extend_triangle_packing (P : Packing G (fun _ : Fin r => 3))
    (hP : P.globallyRainbow)
    (R : RainbowCycle (G.deleteVerticesAndColours (packingVertices P) (packingColours P)) 3) :
    ∃ P' : Packing G (fun _ : Fin (r+1) => 3), P'.globallyRainbow := by
  let R' := liftDeletedCycle (packingVertices P) (packingColours P) R
  have havoid := liftDeletedCycle_avoids (packingVertices P) (packingColours P) R
  have hRv (i : Fin r) : Disjoint R'.vertices (P.cycles i).vertices :=
    havoid.1.mono_right (fun _ hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
  have hRc (i : Fin r) : Disjoint R'.colours (P.cycles i).colours :=
    havoid.2.mono_right (fun _ hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
  let cycles : Fin (r+1) → RainbowCycle G 3 := Fin.cases R' P.cycles
  have hv (i : Fin (r+1)) : (cycles i).vertices =
      Fin.cases R'.vertices (fun j => (P.cycles j).vertices) i := by
    cases i using Fin.cases <;> rfl
  have hc (i : Fin (r+1)) : (cycles i).colours =
      Fin.cases R'.colours (fun j => (P.cycles j).colours) i := by
    cases i using Fin.cases <;> rfl
  have hdis (i j : Fin (r+1)) (hij : i ≠ j) : Disjoint (cycles i).vertices (cycles j).vertices := by
    rw [hv,hv]
    exact disjoint_cons _ _ P.disjoint hRv i j hij
  refine ⟨⟨cycles,hdis⟩, ?_⟩
  intro i j hij
  change Disjoint (cycles i).colours (cycles j).colours
  rw [hc,hc]
  exact disjoint_cons _ _ hP hRc i j hij

/-- If no global packing of size `k` exists, a maximal smaller packing leaves
    a rainbow-triangle-free graph after deleting its vertices and colours. -/
theorem triangle_free_remainder {k : ℕ} (hk : 0 < k)
    (hnone : ¬ ∃ P : Packing G (fun _ : Fin k => 3), P.globallyRainbow) :
    ∃ r < k, ∃ S : Finset V, ∃ Q : Finset C,
      S.card ≤ 3*r ∧ Q.card ≤ 3*r ∧
      ¬ Nonempty (RainbowCycle (G.deleteVerticesAndColours S Q) 3) := by
  classical
  let I := (Finset.range k).filter (fun r =>
    ∃ P : Packing G (fun _ : Fin r => 3), P.globallyRainbow)
  have hzero : 0 ∈ I := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hk, ?_⟩
    let P : Packing G (fun _ : Fin 0 => 3) := {
      cycles := fun i => Fin.elim0 i
      disjoint := fun i => Fin.elim0 i }
    exact ⟨P, fun i => Fin.elim0 i⟩
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image I id ⟨0,hzero⟩
  obtain ⟨hrange,P,hP⟩ := Finset.mem_filter.mp hr
  have hrk := Finset.mem_range.mp hrange
  refine ⟨r,hrk,packingVertices P,packingColours P,
    packingVertices_card_le P,packingColours_card_le P,?_⟩
  rintro ⟨R⟩
  obtain ⟨P',hP'⟩ := extend_triangle_packing P hP R
  by_cases he : r+1=k
  · subst k
    exact hnone ⟨P',hP'⟩
  · have hmem : r+1 ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),P',hP'⟩
    have h := hmax (r+1) hmem
    dsimp only [id] at h
    omega

/-- Palette inclusion when lifting a vertex set from a deleted graph. -/
theorem palette_lift_deleted (S : Finset V) (Q : Finset C)
    (x : {x : V // x ∉ S}) (W : Finset {x : V // x ∉ S}) :
    ((G.deleteVerticesAndColours S Q).paletteTo x W).card ≤
      (G.paletteTo x.val (W.image Subtype.val)).card := by
  classical
  apply Finset.card_le_card
  intro c hc
  obtain ⟨y,hy,ha,he⟩ := ((G.deleteVerticesAndColours S Q).mem_paletteTo _ _ _).mp hc
  exact (G.mem_paletteTo _ _ _).mpr
    ⟨y.val,Finset.mem_image_of_mem Subtype.val hy,ha.1,he⟩

/-- Deleting a finite vertex set gives the expected exact order. -/
theorem card_after_deletion [Fintype V] (S : Finset V) :
    Fintype.card {x : V // x ∉ S} + S.card = Fintype.card V := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]
  exact Nat.sub_add_cancel (Finset.card_le_univ S)

/-- An explicit order threshold for the global rainbow triangle packing theorem. -/
def globalTriangleThreshold (k : ℕ) : ℕ :=
  stabilityThreshold (6*k) 10000 + 3*k +
    100000*(MatchingProof.matchingThreshold k+k+1)

/-- The global rainbow triangle packing theorem, with the original minimum
    colour-degree threshold and a fully explicit sufficiently-large-order bound. -/
theorem global_triangle_packing [Fintype V] {k : ℕ} (hk : 0 < k)
    (hlarge : globalTriangleThreshold k ≤ Fintype.card V)
    (hmin : G.MinimumColourDegreeAtLeast (Fintype.card V/2+k)) :
    ∃ P : Packing G (fun _ : Fin k => 3), P.globallyRainbow := by
  classical
  by_contra hnone
  obtain ⟨r,hrk,S,Q,hS,hQ,hfree⟩ := triangle_free_remainder hk hnone
  let W := {x : V // x ∉ S}
  let H := G.deleteVerticesAndColours S Q
  let n := Fintype.card V
  let h := Fintype.card W
  have horder : h + S.card = n := card_after_deletion S
  have hhn : h ≤ n := by omega
  have hHmin (x : W) : h ≤ 2*H.colourDegree x + 2*(6*k) := by
    have hd := G.minimumColourDegree_after_deletion S Q (n/2+k) hmin x
    change n/2+k-(S.card+Q.card) ≤ H.colourDegree x at hd
    omega
  have hHlarge : stabilityThreshold (6*k) 10000 ≤ h := by
    change stabilityThreshold (6*k) 10000+3*k+
      100000*(MatchingProof.matchingThreshold k+k+1) ≤ n at hlarge
    omega
  obtain ⟨A₀,B₀,hdis₀,hA₀,hB₀,hAB₀,hBA₀⟩ :=
    triangle_stability H (6*k) 10000 (by omega) hfree hHmin hHlarge
  let A := A₀.image (Subtype.val : W → V)
  let B := B₀.image (Subtype.val : W → V)
  let e := n/10000+3*k
  have hAc : A.card=A₀.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hBc : B.card=B₀.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hdiv : h/10000 ≤ n/10000 := Nat.div_le_div_right hhn
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,hbx⟩ := Finset.mem_image.mp hy
    have hab : a=b := Subtype.ext (hax.trans hbx.symm)
    exact Finset.disjoint_left.mp hdis₀ ha (hab ▸ hb)
  have hAs : n ≤ 2*A.card+2*e := by
    change h ≤ 2*A₀.card+2*(h/10000) at hA₀
    dsimp [e]
    omega
  have hBs : n ≤ 2*B.card+2*e := by
    change h ≤ 2*B₀.card+2*(h/10000) at hB₀
    dsimp [e]
    omega
  have hAB : ∀ a ∈ A, B.card ≤ (G.paletteTo a B).card+e := by
    intro a ha
    obtain ⟨a₀,ha₀,rfl⟩ := Finset.mem_image.mp ha
    have hp := palette_lift_deleted (G := G) S Q a₀ B₀
    have hb := hAB₀ a₀ ha₀
    change B₀.card ≤ (H.paletteTo a₀ B₀).card+h/10000 at hb
    change (H.paletteTo a₀ B₀).card ≤ (G.paletteTo a₀.val B).card at hp
    dsimp [e]
    omega
  have hBA : ∀ b ∈ B, A.card ≤ (G.paletteTo b A).card+e := by
    intro b hb
    obtain ⟨b₀,hb₀,rfl⟩ := Finset.mem_image.mp hb
    have hp := palette_lift_deleted (G := G) S Q b₀ A₀
    have ha := hBA₀ b₀ hb₀
    change A₀.card ≤ (H.paletteTo b₀ A₀).card+h/10000 at ha
    change (H.paletteTo b₀ A₀).card ≤ (G.paletteTo b₀.val A).card at hp
    dsimp [e]
    omega
  have hnlarge : 100000*(MatchingProof.matchingThreshold k+k+1) ≤ n := by
    change stabilityThreshold (6*k) 10000+3*k+
      100000*(MatchingProof.matchingThreshold k+k+1) ≤ n at hlarge
    exact (Nat.le_add_left _ _).trans hlarge
  have he : 1000*e ≤ n := by dsimp [e]; omega
  exact hnone (packing_of_stable_pair G A B hk e hmin hdis hAs hBs hAB hBA he hnlarge)

end TriangleProof

/-- The original target, with all quantifiers and hypotheses unchanged. -/
theorem globalTrianglePackingGoal : Unformalized.GlobalTrianglePackingGoal.{u, v} := by
  intro k hk
  refine ⟨TriangleProof.globalTriangleThreshold k, ?_⟩
  intro V C _ _ _ G hlarge hmin
  exact TriangleProof.global_triangle_packing (G := G) (by omega) hlarge hmin

end PrescribedRainbowCycles
