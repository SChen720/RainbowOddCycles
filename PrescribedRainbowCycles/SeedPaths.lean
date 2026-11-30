module

public import PrescribedRainbowCycles.TrianglePaths
/-! PALOMAR MODULE ROLE: Seed path constructions. -/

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








/-- Choose representatives of all colours outside `A`; colours at neighbours
    outside `Y` are charged to `A`. -/
theorem representatives_avoiding (x : V) (Y : Finset V) (A : Finset C)
    (hcover : ∀ y, G.adj x y → y ∉ Y → G.colour x y ∈ A) :
    ∃ S ⊆ Y, (∀ y ∈ S, G.adj x y ∧ G.colour x y ∉ A) ∧
      Set.InjOn (G.colour x) S ∧ G.colourDegree x ≤ S.card+A.card := by
  classical
  obtain ⟨T,hTY,hTa,hTi,hTc⟩ := exists_palette_representatives G x Y
  let S := T.filter (fun y => G.colour x y ∉ A)
  refine ⟨S,(Finset.filter_subset _ _).trans hTY,?_,hTi.mono (Finset.filter_subset _ _),?_⟩
  · intro y hy
    exact ⟨hTa y (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩
  have hp : G.paletteTo x Finset.univ ⊆ S.image (G.colour x) ∪ A := by
    intro c hc
    by_cases hcA : c ∈ A
    · exact Finset.mem_union_right _ hcA
    obtain ⟨y,_,ha,rfl⟩ := (G.mem_paletteTo _ _ _).mp hc
    have hyY : y ∈ Y := by by_contra h; exact hcA (hcover y ha h)
    have hmem : G.colour x y ∈ T.image (G.colour x) := by
      have he : T.image (G.colour x) = G.paletteTo x Y := by
        apply Finset.eq_of_subset_of_card_le
        · intro c hc
          obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hc
          exact (G.mem_paletteTo _ _ _).mpr ⟨w,hTY hw,hTa w hw,rfl⟩
        · rw [Finset.card_image_of_injOn hTi,hTc]
      rw [he]
      exact (G.mem_paletteTo _ _ _).mpr ⟨y,hyY,ha,rfl⟩
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hmem
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w,
      Finset.mem_filter.mpr ⟨hw,by rwa [he]⟩,he⟩)
  exact (Finset.card_le_card hp).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le _))

/-- The explicit structural hypotheses of the manuscript seed argument.
    The identity `|X|+1=D` is equivalent to `|X|=D-1` when `D>0`. -/
structure SeedSetting (z : V) (X Y : Finset V) (α : C) (D B : ℕ) : Prop where
  cover : ∀ v, v=z ∨ v∈X ∨ v∈Y
  z_not_y : z ∉ Y
  disjoint_xy : Disjoint X Y
  card_x : X.card+1=D
  card_y : Y.card ≤ D+B
  minimum : G.MinimumColourDegreeAtLeast D
  spokes : ∀ x ∈ X, G.adj z x ∧ G.colour z x ≠ α
  injective : Set.InjOn (G.colour z) X
  internal : ∀ x ∈ X, ∀ y ∈ X, G.adj x y → G.colour x y=α

variable {G} {z : V} {X Y : Finset V} {α : C} {D B : ℕ}

/-- Every `X` vertex supplies at least `D-2` differently coloured edges into
    `Y`, avoiding both its spoke colour and the internal colour. -/
theorem SeedSetting.representatives (H : SeedSetting G z X Y α D B) (x : V) (hx : x∈X) :
    ∃ S ⊆ Y, (∀ y∈S, G.adj x y ∧ G.colour x y ≠ G.colour z x ∧ G.colour x y ≠ α) ∧
      Set.InjOn (G.colour x) S ∧ D ≤ S.card+2 := by
  obtain ⟨S,hS,hSa,hSi,hSc⟩ := representatives_avoiding G x Y {G.colour z x,α} (by
    intro y ha hy
    rcases H.cover y with rfl | hyX | hyY
    · simp [G.colour_symm ha]
    · simp [H.internal x hx y hyX ha]
    · exact False.elim (hy hyY))
  refine ⟨S,hS,?_,hSi,?_⟩
  · intro y hy
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hSa y hy
  · have hpair : ({G.colour z x,α} : Finset C).card ≤ 2 := by
      simpa using Finset.card_insert_le (G.colour z x) ({α} : Finset C)
    have hd := H.minimum x
    omega


/-- At most `B+2` edges from an `X` vertex to `Y` repeat its spoke colour. -/
theorem SeedSetting.bad_out (H : SeedSetting G z X Y α D B) (x : V) (hx : x∈X) :
    (Y.filter (fun y => G.adj x y ∧ G.colour x y=G.colour z x)).card ≤ B+2 := by
  classical
  obtain ⟨S,hSY,hSa,_,hSc⟩ := H.representatives x hx
  let A := Y.filter (fun y => G.adj x y ∧ G.colour x y=G.colour z x)
  have hdis : Disjoint S A := by
    apply Finset.disjoint_left.mpr
    intro y hy hya
    exact (hSa y hy).2.1 (Finset.mem_filter.mp hya).2.2
  have hAY : A ⊆ Y := Finset.filter_subset _ _
  have hcard := Finset.card_le_card (Finset.union_subset hSY hAY)
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hY := H.card_y
  change A.card ≤ B+2
  omega


/-- The first exceptional set in the seed lemma occupies at most one quarter
    of `X`. -/
theorem SeedSetting.bad_in_card (H : SeedSetting G z X Y α D B) :
    4*(Y.filter (fun y => 4*(B+2) ≤ (unseparated G z X y).card)).card ≤ X.card := by
  classical
  let A := Y.filter (fun y => 4*(B+2) ≤ (unseparated G z X y).card)
  have h := incidence_bound A X (fun y x => G.adj x y ∧ G.colour x y=G.colour z x)
    (4*(B+2)) (B+2) (by
      intro y hy
      convert (Finset.mem_filter.mp hy).2 using 1; congr 2) (by
      intro x hx
      have hAY : A ⊆ Y := Finset.filter_subset _ _
      have h := (Finset.card_le_card (Finset.filter_subset_filter
        (fun y => G.adj x y ∧ G.colour x y=G.colour z x) hAY)).trans (H.bad_out x hx)
      convert h using 1; congr 2)
  apply Nat.le_of_mul_le_mul_right (c := B+2) _ (by omega)
  change A.card*(4*(B+2)) ≤ X.card*(B+2) at h
  change 4*A.card*(B+2) ≤ X.card*(B+2)
  nlinarith


/-- The second exceptional set in the seed proof: few vertices of `Y` have
    small colour-degree into `X`. This uses the proved CMNO corollary. -/
theorem SeedSetting.low_cross_card (H : SeedSetting G z X Y α D B)
    (ℓ h : ℕ) (hℓ : 3 ≤ ℓ) (hfree : ¬ Nonempty (RainbowCycle G ℓ)) :
    (Y.filter (fun y => (G.paletteTo y X).card ≤ h)).card ≤ 2*h+2*B+2+6*ℓ := by
  classical
  let A := Y.filter (fun y => (G.paletteTo y X).card ≤ h)
  by_cases hA : A.Nonempty
  swap
  · have hz : A.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
    change A.card ≤ _
    omega
  obtain ⟨a,ha,hac⟩ := cmno_low_palette G ℓ hℓ hfree A hA
  have hax := (Finset.mem_filter.mp ha).2
  have hAY : A ⊆ Y := Finset.filter_subset _ _
  have hp : G.paletteTo a Finset.univ ⊆ G.paletteTo a X ∪ G.paletteTo a A ∪
      (insert z (Y \ A)).image (G.colour a) := by
    intro c hc
    obtain ⟨y,_,hady,rfl⟩ := (G.mem_paletteTo _ _ _).mp hc
    rcases H.cover y with rfl | hyX | hyY
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        ((G.mem_paletteTo _ _ _).mpr ⟨y,hyX,hady,rfl⟩))
    · by_cases hyA : y∈A
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          ((G.mem_paletteTo _ _ _).mpr ⟨y,hyA,hady,rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hyY,hyA⟩)))
  have h₁ := Finset.card_le_card hp
  have h₂ := Finset.card_union_le (G.paletteTo a X ∪ G.paletteTo a A)
    ((insert z (Y \ A)).image (G.colour a))
  have h₃ := Finset.card_union_le (G.paletteTo a X) (G.paletteTo a A)
  have h₄ := Finset.card_image_le (s := insert z (Y \ A)) (f := G.colour a)
  have h₅ := Finset.card_insert_le z (Y \ A)
  have h₆ := Finset.card_sdiff_add_card_eq_card hAY
  have hY := H.card_y
  have hd := H.minimum a
  change D ≤ (G.paletteTo a Finset.univ).card at hd
  change A.card ≤ _
  omega


/-- One two-edge alternating extension in the seed construction. The new
    terminal spoke colour is unused, so the eventual path can be closed. -/
theorem SeedSetting.extend (H : SeedSetting G z X Y α D B)
    (ℓ : ℕ) (hℓ : 5 ≤ ℓ) (hfree : ¬ Nonempty (RainbowCycle G ℓ))
    (hlarge : 32*(ℓ+B+2) ≤ D) {n : ℕ} (P : RainbowPath G n)
    (hn : n ≤ ℓ-3) (hfirst : first P=z) (hlast : last P∈X) :
    ∃ Q : RainbowPath G (n+2), first Q=z ∧ last Q∈X ∧
      G.colour z (last Q) ∉ pathColours Q := by
  classical
  let h := 4*ℓ+4*(B+2)
  let A₁ := Y.filter (fun y => 4*(B+2) ≤ (unseparated G z X y).card)
  let A₂ := Y.filter (fun y => (G.paletteTo y X).card ≤ h)
  have hA₁ : 4*A₁.card ≤ X.card := H.bad_in_card
  have hA₂ : A₂.card ≤ 14*ℓ+10*B+18 := by
    have hh := H.low_cross_card ℓ h (by omega) hfree
    change A₂.card ≤ 2*h+2*B+2+6*ℓ at hh
    dsimp [h] at hh
    omega
  obtain ⟨S,hSY,hSa,hSi,hSc⟩ := H.representatives (last P) hlast
  let U := A₁ ∪ A₂ ∪ pathVertices P
  have hU₁ := Finset.card_union_le (A₁ ∪ A₂) (pathVertices P)
  have hU₂ := Finset.card_union_le A₁ A₂
  have hPc := path_card P
  have hXc := H.card_x
  have hroom : U.card+2*(pathColours P).card < S.card := by
    dsimp only [U]
    omega
  obtain ⟨y,hy,hyU,hcy,_⟩ := exists_avoiding_two_injective S U (pathColours P)
    (G.colour (last P)) (G.colour (last P)) hSi hSi hroom
  have hyP : y ∉ pathVertices P := fun hy => hyU (Finset.mem_union_right _ hy)
  have hyA₁ : y ∉ A₁ := fun hy => hyU (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
  have hyA₂ : y ∉ A₂ := fun hy => hyU (Finset.mem_union_left _ (Finset.mem_union_right _ hy))
  have hyY := hSY hy
  have hbad : (unseparated G z X y).card < 4*(B+2) := by
    by_contra hn
    exact hyA₁ (Finset.mem_filter.mpr ⟨hyY,by omega⟩)
  have hcross : h < (G.paletteTo y X).card := by
    by_contra hn
    exact hyA₂ (Finset.mem_filter.mpr ⟨hyY,by omega⟩)
  let Q := append P y hyP (hSa y hy).1 hcy
  have hQ := append_data P y hyP (hSa y hy).1 hcy
  obtain ⟨T,hTX,hTa,hTi,hTc⟩ := exists_palette_representatives G y X
  let U' := pathVertices Q ∪ unseparated G z X y
  have hU' := Finset.card_union_le (pathVertices Q) (unseparated G z X y)
  have hQc := path_card Q
  have hroom' : U'.card+2*(pathColours Q).card < T.card := by
    dsimp only [U']
    dsimp only [h] at hcross
    omega
  obtain ⟨x,hx,hxU,hcxy,hczx⟩ := exists_avoiding_two_injective T U' (pathColours Q)
    (G.colour y) (G.colour z) hTi (H.injective.mono hTX) hroom'
  have hxP : x ∉ pathVertices Q := fun h => hxU (Finset.mem_union_left _ h)
  have hxBad : x ∉ unseparated G z X y := fun h => hxU (Finset.mem_union_right _ h)
  have ha : G.adj (last Q) x := by simpa only [Q,hQ.2.1] using hTa x hx
  have hc : G.colour (last Q) x ∉ pathColours Q := by simpa only [Q,hQ.2.1] using hcxy
  have hnew : G.colour z x ≠ G.colour y x := by
    intro he
    apply hxBad
    exact Finset.mem_filter.mpr ⟨hTX hx,G.adj_symm (hTa x hx),
      (G.colour_symm (G.adj_symm (hTa x hx))).trans he.symm⟩
  let R := append Q x hxP ha hc
  have hR := append_data Q x hxP ha hc
  refine ⟨R,?_,?_,?_⟩
  · exact hR.1.trans (hQ.1.trans hfirst)
  · simpa only [R,hR.2.1] using hTX hx
  · simp only [R,hR.2.1,hR.2.2.2,Q,hQ.2.1,Finset.mem_insert,not_or]
    exact ⟨hnew,hczx⟩


/-- Complete alternating-path seed lemma, with the manuscript constant 32.
    The seed is an actual two-edge rainbow path, not a path-existence axiom. -/
theorem SeedSetting.rainbow_cycle (H : SeedSetting G z X Y α D B)
    (ℓ : ℕ) (hℓ : 5 ≤ ℓ) (hodd : Odd ℓ) (hlarge : 32*(ℓ+B+2) ≤ D)
    (P₀ : RainbowPath G 2) (hfirst : first P₀=z) (hlast : last P₀∈X) :
    Nonempty (RainbowCycle G ℓ) := by
  by_contra hfree
  obtain ⟨q,hq⟩ := hodd
  have hℓeq : ℓ=2*q+1 := by omega
  have hpaths : ∀ i, i+2 ≤ q → ∃ P : RainbowPath G (2*(i+2)),
      first P=z ∧ last P∈X ∧ G.colour z (last P) ∉ pathColours P := by
    intro i
    induction i with
    | zero =>
        intro _
        exact H.extend ℓ hℓ hfree hlarge P₀ (by omega) hfirst hlast
    | succ i ih =>
        intro hi
        obtain ⟨P,hPz,hPX,hPC⟩ := ih (by omega)
        have hext := H.extend ℓ hℓ hfree hlarge P (by omega) hPz hPX
        have he : 2*(i+2)+2=2*(i+1+2) := by omega
        rw [he] at hext
        exact hext
  obtain ⟨P,hPz,hPX,hPC⟩ := hpaths (q-2) (by omega)
  have ha : G.adj (last P) (first P) := by
    rw [hPz]
    exact G.adj_symm (H.spokes (last P) hPX).1
  have hc : G.colour (last P) (first P) ∉ pathColours P := by
    rw [G.colour_symm ha,hPz]
    exact hPC
  have he : 2*(q-2+2)+1=ℓ := by omega
  apply hfree
  rw [← he]
  exact ⟨close P (by omega) ha hc⟩

end BridgeProof
end PrescribedRainbowCycles
