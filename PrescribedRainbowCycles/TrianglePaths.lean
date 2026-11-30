module

public import PrescribedRainbowCycles.RainbowCMNO
/-! PALOMAR MODULE ROLE: Triangle-to-path constructions. -/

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






/-- Manuscript triangle-path bound, with an orientation of the triangle
    exposing its two differently coloured consecutive edges. Lengths in
    `endpoints` count edges. The integer inequality is exactly the stated
    factor `3/2` estimate, without rounding ambiguity. -/
theorem triangle_path_oriented (ℓ d : ℕ) (hℓ : 5 ≤ ℓ)
    (hfree : ¬ Nonempty (RainbowCycle G ℓ))
    (hd : G.MinimumColourDegreeAtLeast d) (v x₁ x₂ : V) (Γ : Finset C)
    (h₁ : G.adj v x₁) (h₂ : G.adj v x₂) (h₃ : G.adj x₂ x₁)
    (hne : G.colour v x₂ ≠ G.colour x₂ x₁)
    (hc₁ : G.colour v x₁ ∉ Γ) (hc₂ : G.colour v x₂ ∉ Γ)
    (hc₃ : G.colour x₂ x₁ ∉ Γ) :
    3*d ≤ 2*(endpoints G v (ℓ-2) ∅ Γ).card + 3*(Γ.card+4*ℓ) := by
  classical
  by_cases hsmall : d ≤ Γ.card+4*ℓ
  · omega
  obtain ⟨n,rfl⟩ : ∃ n, ℓ=n+5 := ⟨ℓ-5,by omega⟩
  let F : Finset V := {v,x₂}
  let B : Finset C := Γ ∪ {G.colour v x₁,G.colour v x₂,G.colour x₂ x₁}
  let W := endpoints G x₁ (n+1) F B
  let W' := endpoints G x₁ (n+2) F B
  let Z := endpoints G v (n+3) ∅ Γ
  have hFcard : F.card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le v ({x₂} : Finset V)
  have hBcard : B.card ≤ Γ.card+3 := by
    have h := Finset.card_union_le Γ {G.colour v x₁,G.colour v x₂,G.colour x₂ x₁}
    have h' := Finset.card_insert_le (G.colour v x₁) {G.colour v x₂,G.colour x₂ x₁}
    have h'' : ({G.colour v x₂,G.colour x₂ x₁} : Finset C).card ≤ 2 := by
      simpa only [Finset.card_singleton] using
        Finset.card_insert_le (G.colour v x₂) ({G.colour x₂ x₁} : Finset C)
    dsimp only [B]
    omega
  have hxF : x₁ ∉ F := by
    simp only [F,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun he => G.adj_irrefl v (he ▸ h₁),fun he => G.adj_irrefl x₂ (he ▸ h₃)⟩
  have hWcard : d ≤ W.card+Γ.card+2*n+6 := by
    have h := endpoints_card x₁ F B d n hd hxF (by omega)
    change d ≤ W.card+F.card+B.card+2*n+1 at h
    omega
  have hWnonempty : W.Nonempty := Finset.card_pos.mp (by omega)
  have hWZ : W ⊆ Z := by
    have ha := endpoints_prepend (G := G) x₁ x₂ (n+1) F {v} B
      (insert (G.colour v x₂) Γ) h₃ (by simp [F])
      (by simpa using (fun he : x₂=v => G.adj_irrefl v (he ▸ h₂)))
      (by simp [F]) (by simp [B])
      (by simp only [Finset.mem_insert,not_or]; exact ⟨Ne.symm hne,hc₃⟩)
      (by intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc <;> simp_all [B])
    have hb := endpoints_prepend (G := G) x₂ v (n+2) {v} ∅
      (insert (G.colour v x₂) Γ) Γ h₂ (by simp) (by simp) (by simp)
      (by simp) hc₂ (Finset.subset_insert _ _)
    exact ha.trans hb
  have hW'Z : W' ⊆ Z := by
    exact endpoints_prepend (G := G) x₁ v (n+2) F ∅ B Γ h₁
      (by simp [F]) (by simp) (by simp) (by simp [B]) hc₁ Finset.subset_union_left
  obtain ⟨w,hw,hpal⟩ := cmno_low_palette G (n+5) (by omega) hfree W hWnonempty
  obtain ⟨P,hPx,hPw,hPF,hPB⟩ := (Finset.mem_filter.mp hw).2
  have hext := endpoints_extension_outside P F W B hPF hPB
  rw [hPx,hPw] at hext
  have hwdeg := hd w
  have hnew : d ≤ (W' \ W).card + W.card/2+Γ.card+5*n+23 := by
    change G.colourDegree w ≤ (W' \ W).card + (G.paletteTo w W).card +
      F.card+B.card+2*(n+1)+1 at hext
    omega
  have hunion : W ∪ W' ⊆ Z := Finset.union_subset hWZ hW'Z
  have hcount := Finset.card_le_card hunion
  have hsplit := Finset.card_sdiff_add_card W' W
  rw [Finset.union_comm W' W] at hsplit
  have hcount' : W.card+(W' \ W).card ≤ Z.card := by omega
  have hresult : 3*d ≤ 2*Z.card + 3*(Γ.card+4*(n+5)) := by omega
  simpa only [show n+5-2=n+3 by omega] using hresult


/-- The manuscript triangle-path lemma for any nonmonochromatic triangle
    and any chosen vertex of that triangle. -/
theorem triangle_path (ℓ d : ℕ) (hℓ : 5 ≤ ℓ)
    (hfree : ¬ Nonempty (RainbowCycle G ℓ))
    (hd : G.MinimumColourDegreeAtLeast d) (v x y : V) (Γ : Finset C)
    (hvx : G.adj v x) (hxy : G.adj x y) (hvy : G.adj v y)
    (hmono : ¬ (G.colour v x = G.colour v y ∧ G.colour x y = G.colour v y))
    (hcx : G.colour v x ∉ Γ) (hcy : G.colour v y ∉ Γ) (hcxy : G.colour x y ∉ Γ) :
    3*d ≤ 2*(endpoints G v (ℓ-2) ∅ Γ).card + 3*(Γ.card+4*ℓ) := by
  by_cases hne : G.colour v y ≠ G.colour x y
  · apply triangle_path_oriented G ℓ d hℓ hfree hd v x y Γ hvx hvy (G.adj_symm hxy)
    · simpa only [G.colour_symm (G.adj_symm hxy)] using hne
    · exact hcx
    · exact hcy
    · simpa only [G.colour_symm (G.adj_symm hxy)] using hcxy
  · have he : G.colour v y = G.colour x y := not_not.mp hne
    apply triangle_path_oriented G ℓ d hℓ hfree hd v y x Γ hvy hvx hxy
    · intro hc
      exact hmono ⟨hc.trans he.symm,he.symm⟩
    · exact hcy
    · exact hcx
    · exact hcxy

end BridgeProof
end PrescribedRainbowCycles
