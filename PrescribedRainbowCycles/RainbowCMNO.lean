module

public import PrescribedRainbowCycles.RainbowAverage
/-! PALOMAR MODULE ROLE: CMNO-type colour-degree estimates. -/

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




/-- The finite colour-degree cycle bound used in CMNO Corollary 3.6,
    first for a colour-reduced graph. The proof uses only finite counting. -/
theorem rainbow_cycle_of_min_colour_degree_reduced [Nonempty V]
    (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (hr : ColourReduced G)
    (hd : G.MinimumColourDegreeAtLeast (Fintype.card V / 2 + 3*ℓ+1)) :
    Nonempty (RainbowCycle G ℓ) := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, ℓ=n+3 := ⟨ℓ-3,by omega⟩
  by_contra hfree
  let d := Fintype.card V / 2 + 3*(n+3)+1
  let a : V := Classical.arbitrary V
  have hpos : 0 < (G.paletteTo a Finset.univ).card := by
    have h := hd a
    change d ≤ (G.paletteTo a Finset.univ).card at h
    dsimp [d] at h
    omega
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hpos
  obtain ⟨b,_,hab,_⟩ := (G.mem_paletteTo _ _ _).mp hc
  obtain ⟨v,c,hU,hm⟩ := exists_max_mono G hab
  obtain ⟨X₀,hX₀,hXi₀,hXc₀⟩ := exists_other_colour_reps G hU
  have hsize : Fintype.card V / 2 ≤ X₀.card := by
    have h := hd v
    omega
  obtain ⟨X,hsub,hXc⟩ := Finset.exists_subset_card_eq hsize
  have hX : ∀ x ∈ X, G.adj v x ∧ G.colour v x ≠ c := fun x hx => hX₀ x (hsub hx)
  have hXi : Set.InjOn (G.colour v) X := hXi₀.mono hsub
  let U := monoNeighbours G v c
  let R := U.card
  let Y := endpoints G v (n+1) ∅ {c}
  have hYc : d ≤ Y.card+2*n+2 := by
    have h := endpoints_card v ∅ {c} d n hd (by simp) (by simp [d]; omega)
    simp only [Finset.card_empty,Finset.card_singleton] at h
    change d ≤ Y.card+0+1+2*n+1 at h
    omega
  have hYpos : 0 < Y.card := by dsimp [d] at hYc; omega
  have hYX : X.card ≤ Y.card := by dsimp [d] at hYc; omega
  have hvY : v ∉ Y := by
    intro hv
    obtain ⟨P,hPv,hPy,_,_⟩ := (Finset.mem_filter.mp hv).2
    have hi := P.injective (hPy.trans hPv.symm)
    have hi' := congrArg Fin.val hi
    simp at hi'
  have hT : ∀ x ∈ X ∪ U, G.adj v x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hX x hx).1
    · exact (Finset.mem_filter.mp hx).2.1
  have hsig : ∀ y ∈ Y, (sigmaColours G v (X ∪ U) y).card ≤ 3*(n+3) := by
    intro y hy
    obtain ⟨P,hPv,hPy,_,havoid⟩ := (Finset.mem_filter.mp hy).2
    have havoid' : c ∉ pathColours P := by
      exact fun hc => (Finset.disjoint_left.mp havoid hc) (Finset.mem_singleton_self _)
    have hu : ∀ x ∈ X ∪ U, ∀ z ∈ X ∪ U,
        G.colour (first P) x = G.colour (first P) z →
        G.colour (first P) x ∈ pathColours P → x=z := by
      rw [hPv]
      intro x hx z hz he hcP
      have hxX : x ∈ X := by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hx
        · exact False.elim (havoid' ((Finset.mem_filter.mp hx).2.2 ▸ hcP))
      have hzX : z ∈ X := by
        rcases Finset.mem_union.mp hz with hz | hz
        · exact hz
        · exact False.elim (havoid' (he.trans (Finset.mem_filter.mp hz).2.2 ▸ hcP))
      exact hXi hxX hzX he
    have h := path_separation P (by omega) (X ∪ U) (by simpa only [hPv] using hT) hu
      (by simpa only [Nat.add_assoc] using hfree)
    simpa only [hPv,hPy,Nat.add_assoc] using h
  have hdis : Disjoint X U := by
    apply Finset.disjoint_left.mpr
    intro x hx hxu
    exact (hX x hx).2 (Finset.mem_filter.mp hxu).2.2
  have havg := average_sigma G hr v (X ∪ U) Y hT hvY d R (fun y _ => hd y) hm
  have hsum := Finset.sum_le_sum hsig
  simp only [Finset.sum_const,smul_eq_mul] at hsum
  have huniq := uniqueSpokes_mono_union G v c X
  rw [Finset.card_union_of_disjoint hdis] at havg
  have hR : 0 < R := Finset.card_pos.mpr hU
  have hRsub : R-1+1=R := by omega
  have hmul : (R-1)*X.card ≤ (R-1)*Y.card := Nat.mul_le_mul_left _ hYX
  have hineq : (d+X.card+1)*Y.card ≤ (Fintype.card V+3*(n+3))*Y.card := by
    change (R-1)*(uniqueSpokes G v (X ∪ U)).card ≤ (R-1)*X.card at huniq
    nlinarith
  have hfinal := Nat.le_of_mul_le_mul_right hineq hYpos
  dsimp [d] at hfinal
  omega


/-- Finite specialization of CMNO Corollary 3.6, proved here rather than
    imported as an external assumption. -/
theorem rainbow_cycle_of_min_colour_degree [Nonempty V]
    (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (hd : G.MinimumColourDegreeAtLeast (Fintype.card V / 2 + 3*ℓ+1)) :
    Nonempty (RainbowCycle G ℓ) := by
  obtain ⟨F,hc,hs,hp,hr⟩ := exists_colourReduced G
  have hdF : F.MinimumColourDegreeAtLeast (Fintype.card V / 2+3*ℓ+1) := by
    intro x
    have he : F.colourDegree x = G.colourDegree x := congrArg Finset.card (hp x)
    rw [he]
    exact hd x
  obtain ⟨R⟩ := rainbow_cycle_of_min_colour_degree_reduced F ℓ hℓ hr hdF
  exact ⟨{ R with
    adjacent := fun i => hs _ _ (R.adjacent i)
    colours_injective := by simpa only [hc] using R.colours_injective }⟩


/-- Contrapositive form needed for induced subgraphs in triangle-path and seed
    arguments. Nonemptiness is explicit, as required by an existential vertex. -/
theorem cmno_low_colour_degree [Nonempty V] (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (hfree : ¬ Nonempty (RainbowCycle G ℓ)) :
    ∃ v, G.colourDegree v ≤ Fintype.card V / 2 + 3*ℓ := by
  by_contra h
  push Not at h
  apply hfree
  apply rainbow_cycle_of_min_colour_degree G ℓ hℓ
  intro v
  exact h v


omit [Fintype V] in
/-- CMNO for an induced nonempty vertex set, stated directly with palettes. -/
theorem cmno_low_palette (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (hfree : ¬ Nonempty (RainbowCycle G ℓ)) (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S, (G.paletteTo v S).card ≤ S.card / 2 + 3*ℓ := by
  classical
  have : Nonempty S := by obtain ⟨x,hx⟩ := hS; exact ⟨⟨x,hx⟩⟩
  have hfreeS : ¬ Nonempty (RainbowCycle (induce G S) ℓ) := by
    rintro ⟨R⟩
    apply hfree
    exact ⟨{
      length_ge_three := R.length_ge_three
      vertex := fun i => (R.vertex i).val
      vertex_injective := Subtype.val_injective.comp R.vertex_injective
      adjacent := R.adjacent
      colours_injective := R.colours_injective }⟩
  obtain ⟨v,hv⟩ := cmno_low_colour_degree (induce G S) ℓ hℓ hfreeS
  refine ⟨v.val,v.property,?_⟩
  simpa only [ColouredGraph.colourDegree,palette_induce,Fintype.card_coe] using hv

end BridgeProof
end PrescribedRainbowCycles
