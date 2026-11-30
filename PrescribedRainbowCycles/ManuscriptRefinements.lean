module

public import PrescribedRainbowCycles.UpperBounds
public import Mathlib.Data.Nat.Factorial.Basic

/-! Quantitative statements accompanying the 1130 manuscript. -/
/-! Quantitative and graph-reduction details of the revised manuscript. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

namespace PrescribedRainbowCycles
namespace FiniteSunflower

variable {α : Type u} [DecidableEq α]

/-- Either find b disjoint sets or cover the family with at most a(b−1) points. -/
theorem disjoint_or_cover_pred (F : Finset (Finset α)) (a b : ℕ)
    (ha : ∀ A ∈ F, A.card = a) (haPos : 0 < a) (hb : 1 ≤ b) :
    (∃ M ⊆ F, M.card = b ∧ PairwiseDisjoint M) ∨
    ∃ U : Finset α, U.card ≤ a * (b-1) ∧ ∀ A ∈ F, ∃ x ∈ A, x ∈ U := by
  classical
  obtain ⟨M, hMF, hcard, hdis⟩ | hcover := disjoint_or_small_cover F a (b-1) ha haPos
  · let U := M.biUnion id
    by_cases hit : ∀ A ∈ F, ∃ x ∈ A, x ∈ U
    · right
      refine ⟨U, ?_, hit⟩
      calc
        U.card ≤ M.card * a := Finset.card_biUnion_le_card_mul M id a (fun A h => (ha A (hMF h)).le)
        _ = a * (b-1) := by rw [hcard, Nat.mul_comm]
    · push Not at hit
      obtain ⟨A, hAF, hmiss⟩ := hit
      have hd (B : Finset α) (hB : B ∈ M) : Disjoint A B :=
        Finset.disjoint_left.mpr fun x hx h => hmiss x hx (Finset.mem_biUnion.mpr ⟨B, hB, h⟩)
      have hAM : A ∉ M := by
        intro h
        have hzero := disjoint_self.mp (hd A h)
        have hsize := ha A hAF
        simp [hzero] at hsize
        omega
      left
      refine ⟨insert A M, Finset.insert_subset hAF hMF, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hAM, hcard]
        omega
      · intro B hB D hD hne
        rcases Finset.mem_insert.mp hB with he | hBM
        · subst B
          rcases Finset.mem_insert.mp hD with he | hDM
          · exact (hne he.symm).elim
          · exact hd _ hDM
        · rcases Finset.mem_insert.mp hD with he | hDM
          · subst D; exact (hd _ hBM).symm
          · exact hdis _ hBM _ hDM hne
  · exact Or.inr hcover

/-- Erdős–Rado's strict factorial bound for distinct uniform sets. -/
theorem exists_sunflower_factorial (a b : ℕ) (hb : 2 ≤ b) (F : Finset (Finset α))
    (hUniform : ∀ A ∈ F, A.card = a) (hLarge : a.factorial * (b-1)^a < F.card) :
    ∃ S ⊆ F, S.card = b ∧ ∃ core, IsSunflower S core := by
  classical
  induction a generalizing F with
  | zero =>
    apply exists_sunflower 0 b F hUniform
    simpa [bound] using hLarge
  | succ a ih =>
    obtain ⟨S, hSF, hcard, hdis⟩ | ⟨U, hU, hit⟩ :=
      disjoint_or_cover_pred F (a+1) b hUniform (by omega) (by omega)
    · exact ⟨S, hSF, hcard, ∅, fun _ _ => Finset.empty_subset _,
        fun A hA B hB hn => Finset.disjoint_iff_inter_eq_empty.mp (hdis A hA B hB hn)⟩
    · let t := a.factorial * (b-1)^a
      have hsize : U.card * t < F.card := calc
        _ ≤ ((a+1)*(b-1))*t := Nat.mul_le_mul_right t hU
        _ = (a+1).factorial * (b-1)^(a+1) := by
          simp only [t, Nat.factorial_succ, pow_succ]; ac_rfl
        _ < _ := hLarge
      obtain ⟨x, _, hx⟩ := exists_frequent_element F U t hit hsize
      let T := F.filter (fun A => x ∈ A)
      let E := T.image (fun A => A.erase x)
      have hT (A : Finset α) (h : A ∈ T) : A ∈ F ∧ x ∈ A := Finset.mem_filter.mp h
      have hc : E.card = T.card := Finset.card_image_iff.mpr (by
        intro A hA B hB he
        simpa only [Finset.insert_erase (hT A hA).2, Finset.insert_erase (hT B hB).2]
          using congrArg (insert x) he)
      have hu : ∀ A ∈ E, A.card = a := by
        intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        rw [Finset.card_erase_of_mem (hT B hB).2, hUniform B (hT B hB).1]
        omega
      obtain ⟨S, hSE, hcard, core, hsun⟩ := ih E hu (by rw [hc]; exact hx)
      have hnot (A : Finset α) (hA : A ∈ S) : x ∉ A := by
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp (hSE hA)
        exact Finset.notMem_erase x B
      refine ⟨S.image (insert x), ?_, ?_, insert x core, sunflower_insert S core x hsun⟩
      · intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp (hSE hB)
        rw [Finset.insert_erase (hT D hD).2]
        exact (hT D hD).1
      · rw [← hcard]
        apply Finset.card_image_iff.mpr
        intro A hA B hB heq
        simpa [hnot A hA, hnot B hB] using congrArg (fun D : Finset α => D.erase x) heq

end FiniteSunflower

namespace MatchingProof

/-- Lemma 2.2 with the sufficient value printed in the revised proof. -/
theorem rainbow_matching_of_factorial_bound {V : Type u} {C : Type v}
    [Fintype V] [DecidableEq V] [DecidableEq C] (G : ColouredGraph V C) (k : ℕ) (hk : 0 < k)
    (hSize : (k+1) * (2*k+1).factorial * (petalCount k-1)^(2*k+1) + 1 ≤
      (Finset.univ.filter (fun x : V => k ≤ G.colourDegree x)).card) :
    Nonempty (RainbowMatching G k) := by
  classical
  let W := Finset.univ.filter (fun x : V => k ≤ G.colourDegree x)
  have hex (v : W) := exists_rainbowStar G v.val k (Finset.mem_filter.mp v.property).2
  let stars (v : W) := Classical.choose (hex v)
  have center (v : W) : (stars v).center = v.val := Classical.choose_spec (hex v)
  have inj : Function.Injective (fun v => (stars v).center) := by
    intro v w h
    exact Subtype.ext (by simpa only [center] using h)
  let F := Finset.univ.image (fun v : W => (stars v).record)
  have count : W.card ≤ (k+1)*F.card := by
    simpa [F] using many_distinct_records hk Finset.univ stars inj.injOn
  have large : (2*k+1).factorial * (petalCount k-1)^(2*k+1) < F.card := by
    by_contra! h
    have hh := count.trans (Nat.mul_le_mul_left (k+1) h)
    rw [← Nat.mul_assoc] at hh
    change _ ≤ W.card at hSize
    omega
  have uniform : ∀ A ∈ F, A.card = 2*k+1 := by
    intro A h
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h
    exact (stars v).card_record hk
  obtain ⟨S, hSF, hcard, core, hsun⟩ := FiniteSunflower.exists_sunflower_factorial
    (2*k+1) (petalCount k) (by unfold petalCount; omega) F uniform large
  have pre (A : S) : ∃ v : W, (stars v).record = A.val := by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (hSF A.property)
    exact ⟨v, hv⟩
  let rep (A : S) := Classical.choose (pre A)
  have rec_eq (A : S) : (stars (rep A)).record = A.val := Classical.choose_spec (pre A)
  have inj_rep : Function.Injective rep := by
    intro A B h
    exact Subtype.ext ((rec_eq A).symm.trans ((congrArg (fun v => (stars v).record) h).trans (rec_eq B)))
  apply matching_of_sunflower_stars hk (fun A => stars (rep A)) (inj.comp inj_rep) core
  · intro A; rw [rec_eq]; exact hsun.1 _ A.property
  · intro A B hab; rw [rec_eq, rec_eq]
    exact (hsun.2 _ A.property _ B.property (fun h => hab (Subtype.ext h))).le
  · rw [Fintype.card_coe, hcard]; exact le_rfl

end MatchingProof

namespace BridgeProof

open TriangleProof
variable {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Charge inadmissible vertices to D and discarded colours to B. The palette
on W is discarded as well, so every counted extension ends outside W. -/
theorem endpoint_extension_charge {G : ColouredGraph V C} {n : ℕ} (P : RainbowPath G n)
    (F W D : Finset V) (Γ B : Finset C) (hF : Disjoint (pathVertices P) F)
    (hΓ : Disjoint (pathColours P) Γ) (hp : pathColours P ⊆ B) (hg : Γ ⊆ B)
    (hbad : ∀ y, G.adj (last P) y → y ∉ D → G.colour (last P) y ∉ B →
      y ∉ pathVertices P ∧ y ∉ F) :
    G.colourDegree (last P) ≤ ((endpoints G (first P) (n+1) F Γ) \ W).card +
      (G.paletteTo (last P) W).card + D.card + B.card := by
  let A := B ∪ G.paletteTo (last P) W
  let E := endpoints G (first P) (n+1) F Γ \ W
  have cov : (G.paletteTo (last P) (Finset.univ \ D) \ A) ⊆ E.image (G.colour (last P)) := by
    intro c hc
    obtain ⟨hcV,hcA⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨y,hy,hadj,rfl⟩ := (G.mem_paletteTo _ _ _).mp hcV
    have hcB := fun h => hcA (Finset.mem_union_left _ h)
    obtain ⟨hyP,hyF⟩ := hbad y hadj (Finset.mem_sdiff.mp hy).2 hcB
    have hcP := fun h => hcB (hp h)
    have data := append_data P y hyP hadj hcP
    refine Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,append P y hyP hadj hcP,data.1,data.2.1,?_,?_⟩
      · rw [data.2.2.1,Finset.disjoint_insert_left]; exact ⟨hyF,hF⟩
      · rw [data.2.2.2,Finset.disjoint_insert_left]; exact ⟨fun h => hcB (hg h),hΓ⟩
    · exact fun h => hcA (Finset.mem_union_right _ ((G.mem_paletteTo _ _ _).mpr ⟨y,h,hadj,rfl⟩))
  have loss := G.colour_degree_after_vertices_and_colours (last P) D A
  have he : _ ≤ E.card := (Finset.card_le_card cov).trans Finset.card_image_le
  have ha : A.card ≤ _ := Finset.card_union_le B (G.paletteTo (last P) W)
  dsimp only [E] at he
  omega

/-- In the path extension count the current vertex has no loop and the
edge back to its predecessor has an already used colour (Lemma 3.3). -/
theorem endpoints_extension_precise {G : ColouredGraph V C} {n : ℕ} (P : RainbowPath G (n+1))
    (F W : Finset V) (Γ : Finset C)
    (hF : Disjoint (pathVertices P) F) (hΓ : Disjoint (pathColours P) Γ) :
    G.colourDegree (last P) ≤ ((endpoints G (first P) (n+2) F Γ) \ W).card +
      (G.paletteTo (last P) W).card + F.card + Γ.card + 2*n+1 := by
  let i := Fin.last n
  let prev := P.vertex i.castSucc
  have edge : G.adj prev (last P) := P.adjacent i
  have used : G.colour prev (last P) ∈ pathColours P :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let R := ((pathVertices P).erase (last P)).erase prev
  have hl : last P ∈ pathVertices P := Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have hp : prev ∈ (pathVertices P).erase (last P) := Finset.mem_erase.mpr
    ⟨fun h => G.adj_irrefl _ (h ▸ edge), Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have hR : R.card = n := by
    simp only [R, Finset.card_erase_of_mem hp, Finset.card_erase_of_mem hl, (path_card P).1]
    omega
  have count := endpoint_extension_charge P F W (F ∪ R) Γ (Γ ∪ pathColours P) hF hΓ
    Finset.subset_union_right Finset.subset_union_left (by
      intro y ha hD hc
      have hy₁ : y ≠ last P := by rintro rfl; exact G.adj_irrefl _ ha
      have hy₂ : y ≠ prev := by
        rintro rfl
        exact hc (Finset.mem_union_right _ (by simpa only [G.colour_symm ha] using used))
      exact ⟨fun h => hD (Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨hy₂,Finset.mem_erase.mpr ⟨hy₁,h⟩⟩)), fun h => hD (Finset.mem_union_left _ h)⟩)
  rw [show n+1+1 = n+2 by omega] at count
  have hc := (path_card P).2
  have h₁ := Finset.card_union_le F R
  have h₂ := Finset.card_union_le Γ (pathColours P)
  omega

/-- For the first step of the triangle construction, deleting the triangle
colours already prevents both forbidden triangle vertices. -/
theorem triangle_first_endpoints {G : ColouredGraph V C} (x v y : V) (B : Finset C)
    (hxv : G.adj x v) (hxy : G.adj x y) (hv : G.colour x v ∈ B) (hy : G.colour x y ∈ B) :
    G.colourDegree x ≤ (endpoints G x 1 {v,y} B).card + B.card := by
  have hF : Disjoint (pathVertices (singleton (G := G) x)) ({v,y} : Finset V) := by
    have h₁ : x ≠ v := fun h => G.adj_irrefl _ (h ▸ hxv)
    have h₂ : x ≠ y := fun h => G.adj_irrefl _ (h ▸ hxy)
    simpa [pathVertices, singleton] using And.intro h₁ h₂
  have h := endpoint_extension_charge (singleton (G := G) x) {v,y} ∅ ∅ B B hF
    (by simp [pathColours]) (by simp [pathColours]) (fun _ h => h) (by
      intro z hz _ hc
      change G.adj x z at hz
      change G.colour x z ∉ B at hc
      have hzx : z ≠ x := by rintro rfl; exact G.adj_irrefl _ hz
      have hzv : z ≠ v := by rintro rfl; exact hc hv
      have hzy : z ≠ y := by rintro rfl; exact hc hy
      simpa [pathVertices,singleton] using And.intro hzx (And.intro hzv hzy))
  simpa [first, last, singleton, ColouredGraph.paletteTo] using h

/-- Uniform version of |W_j| ≥ s−2j, with j = n+2 vertices. Here B
contains the forbidden colours and the at most three triangle colours. -/
theorem triangle_prefix_endpoints {G : ColouredGraph V C} (x v y : V) (B : Finset C)
    (hxv : G.adj x v) (hxy : G.adj x y) (hv : G.colour x v ∈ B) (hy : G.colour x y ∈ B)
    (d : ℕ) (hd : G.MinimumColourDegreeAtLeast d) (n : ℕ) :
    d ≤ (endpoints G x (n+1) {v,y} B).card + B.card + 2*n+1 := by
  induction n with
  | zero =>
    have h := (hd x).trans (triangle_first_endpoints x v y B hxv hxy hv hy)
    change d ≤ (endpoints G x 1 {v,y} B).card + B.card + 0 + 1
    omega
  | succ n ih =>
    by_cases hs : d ≤ B.card + 2*(n+1)+1
    · omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (endpoints G x (n+1) {v,y} B).card by omega)
    obtain ⟨P,hx,hw',hF,hB⟩ := (Finset.mem_filter.mp hw).2
    have h := (hd (last P)).trans (endpoints_extension_precise P {v,y} ∅ B hF hB)
    rw [hx] at h
    simp only [Finset.sdiff_empty, ColouredGraph.paletteTo, Finset.filter_empty,
      Finset.image_empty, Finset.card_empty, Nat.add_zero] at h
    have hp : ({v,y} : Finset V).card ≤ 2 := by simpa using Finset.card_insert_le v ({y} : Finset V)
    change d ≤ (endpoints G x (n+2) {v,y} B).card + B.card + 2*(n+1)+1
    omega

/-- The refined outside-W count in Lemma 3.3. For ℓ=q+5 and
|B|≤|Γ|+3 the loss is at most |Γ|+5ℓ−4, before the internal palette cost. -/
theorem triangle_prefix_outside {G : ColouredGraph V C} (q d : ℕ) (x v y : V) (B : Finset C)
    (hfree : ¬ Nonempty (RainbowCycle G (q+5))) (hd : G.MinimumColourDegreeAtLeast d)
    (hW : (endpoints G x (q+1) {v,y} B).Nonempty) :
    let W := endpoints G x (q+1) {v,y} B
    d ≤ ((endpoints G x (q+2) {v,y} B) \ W).card + W.card/2 + B.card + 5*q+18 := by
  let W := endpoints G x (q+1) {v,y} B
  obtain ⟨w,hw,hpal⟩ := cmno_low_palette G (q+5) (by omega) hfree W hW
  obtain ⟨P,hx,hw',hF,hB⟩ := (Finset.mem_filter.mp hw).2
  have he := (hd (last P)).trans (endpoints_extension_precise P {v,y} W B hF hB)
  rw [hx,hw'] at he
  have hp : ({v,y} : Finset V).card ≤ 2 := by simpa using Finset.card_insert_le v ({y} : Finset V)
  change d ≤ ((endpoints G x (q+2) {v,y} B) \ W).card + W.card/2 + B.card + 5*q+18
  omega

/-- A spanning subgraph minimal for the given degree bound. Taking d to be
the actual minimum of G gives precisely the paper's H₀. -/
theorem exists_edge_minimal_core (G : ColouredGraph V C) (d : ℕ)
    (hd : G.MinimumColourDegreeAtLeast d) :
    ∃ F : ColouredGraph V C, F.colour = G.colour ∧
      (∀ x y, F.adj x y → G.adj x y) ∧ F.MinimumColourDegreeAtLeast d ∧
      (∀ x y, F.adj x y → ∃ v, (eraseEdge F x y).colourDegree v < d) ∧ ColourReduced F := by
  classical
  let arcs (H : ColouredGraph V C) := Finset.univ.filter (fun e : V × V => H.adj e.1 e.2)
  induction hn : (arcs G).card using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases minimal : ∀ x y, G.adj x y → ∃ v, (eraseEdge G x y).colourDegree v < d
    · refine ⟨G, rfl, fun _ _ h => h, hd, minimal, ?_⟩
      intro x y hxy
      by_contra! repeated
      obtain ⟨⟨a, hxa, hca, hay⟩, ⟨b, hyb, hcb, hbx⟩⟩ := repeated
      obtain ⟨w, hw⟩ := minimal x y hxy
      have hp := palette_erase_repeated G hxy hxa hay hca hyb hbx hcb w
      exact (Nat.not_lt_of_ge (hd w)) (by simpa only [ColouredGraph.colourDegree, hp] using hw)
    · push Not at minimal
      obtain ⟨x,y,hxy,hm⟩ := minimal
      let F := eraseEdge G x y
      have hsub : arcs F ⊆ arcs G := fun e h =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      have hlt : (arcs F).card < n := by
        rw [← hn]
        apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
        intro h
        have hmxy : (x,y) ∈ arcs F := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        exact (Finset.mem_filter.mp hmxy).2.2.1 ⟨rfl,rfl⟩
      obtain ⟨K, hc, hs, hk, hmin, hr⟩ := ih _ hlt F hm rfl
      exact ⟨K, hc, fun a b h => (hs a b h).1, hk, hmin, hr⟩

/-- In a rainbow triangle, at most one of the restored neighbours at x
has any fixed colour c, including when x lies outside the triangle. -/
theorem restore_triangle_mono_le_one_more (G F : ColouredGraph V C) (hc : F.colour = G.colour)
    (T : RainbowCycle G 3) (x : V) (c : C) :
    (monoNeighbours (restoreInduced G F hc T.vertices) x c).card ≤
      (monoNeighbours F x c).card + 1 := by
  classical
  let old := monoNeighbours F x c
  let allN := monoNeighbours (restoreInduced G F hc T.vertices) x c
  have fresh (y : V) (hy : y ∈ allN \ old) :
      G.adj x y ∧ x ∈ T.vertices ∧ y ∈ T.vertices ∧ G.colour x y = c := by
    obtain ⟨hnew,hnot⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨_, hedge, hcol⟩ := Finset.mem_filter.mp hnew
    change G.colour x y = c at hcol
    rcases hedge with h | h
    · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by simpa only [hc] using hcol⟩)).elim
    · exact ⟨h.1,h.2.1,h.2.2,hcol⟩
  have casesT (w : V) (hw : w ∈ T.vertices) :
      w = T.vertex 0 ∨ w = T.vertex 1 ∨ w = T.vertex 2 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    fin_cases i <;> simp
  have uniq : (allN \ old).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨hxy,hx,hyT,hcy⟩ := fresh y hy
    obtain ⟨hxz,_,hzT,hcz⟩ := fresh z hz
    obtain ⟨h01,h12,h20,hc01,hc12,hc20⟩ := rainbowTriangle_data G T
    have s01 := G.colour_symm h01
    have s12 := G.colour_symm h12
    have s20 := G.colour_symm h20
    rcases casesT x hx with rfl | rfl | rfl <;>
      rcases casesT y hyT with rfl | rfl | rfl <;>
      rcases casesT z hzT with rfl | rfl | rfl <;>
      first | rfl | exact (G.adj_irrefl _ hxy).elim | exact (G.adj_irrefl _ hxz).elim | grind
  have bound := Finset.card_le_card (Finset.inter_subset_right (s₁ := allN) (s₂ := old))
  have split := Finset.card_sdiff_add_card_inter allN old
  change allN.card ≤ old.card + 1
  omega

/-- The numerical order witness from the proof of Theorem 3.5 also suffices
for the existing bridge proof, including its generic +3 restoration estimate. -/
theorem bounded_defect_bridge_manuscript (G : ColouredGraph V C) (ℓ t : ℕ)
    (hℓ : 5 ≤ ℓ) (hodd : Odd ℓ)
    (hn : 2 * (24*ℓ*(12*ℓ+8*t+5)+1+t) ≤ Fintype.card V)
    (hd : G.MinimumColourDegreeAtLeast (Fintype.card V/2-t))
    (htriangle : Nonempty (RainbowCycle G 3)) : Nonempty (RainbowCycle G ℓ) := by
  have hQ : bridgeDegreeThreshold ℓ t ≤ 24*ℓ*(12*ℓ+8*t+5)+1 := by
    unfold bridgeDegreeThreshold
    nlinarith [Nat.mul_le_mul_right ℓ hℓ, Nat.mul_le_mul_right t hℓ]
  exact bounded_defect_bridge G ℓ t hℓ hodd (by omega) hd htriangle

end BridgeProof

namespace UpperProof

variable {V : Type u} {C : Type v} [DecidableEq V] [DecidableEq C] {G : ColouredGraph V C}
variable {k : ℕ}

/-- The other cycles forbid at most one colour per deleted vertex in total. -/
theorem family_colours_le_vertices (keep : Bool) (F : Fin k → CyclePacket G)
    (hF : FamilyValid keep F) (I : Finset (Fin k)) :
    (I.biUnion (fun i => (F i).2.colours)).card ≤ (I.biUnion (fun i => (F i).2.vertices)).card := by
  rw [Finset.card_biUnion (fun i _ j _ h => hF.1 i j h)]
  calc
    _ ≤ ∑ i ∈ I, (F i).2.colours.card := Finset.card_biUnion_le
    _ = _ := by simp only [RainbowCycle.card_colours, RainbowCycle.card_vertices]

/-- Degree loss from the current packing with b equal to the actual number
of deleted vertices: b in componentwise mode, at most 2b in global mode. -/
theorem replacement_degree_loss [Fintype V] (keep : Bool) (F : Fin k → CyclePacket G)
    (hF : FamilyValid keep F) (q : Fin k) (d : ℕ) (hd : G.MinimumColourDegreeAtLeast d) :
    let I := Finset.univ.erase q
    let S := I.biUnion (fun i => (F i).2.vertices)
    let A := I.biUnion (fun i => (F i).2.colours)
    (G.deleteVerticesAndColours S (if keep then A else ∅)).MinimumColourDegreeAtLeast
      (d - (if keep then 2*S.card else S.card)) := by
  dsimp only
  let I := Finset.univ.erase q
  let S := I.biUnion (fun i => (F i).2.vertices)
  let A := I.biUnion (fun i => (F i).2.colours)
  have hA : A.card ≤ S.card := family_colours_le_vertices keep F hF I
  cases keep with
  | false => simpa [I,S] using G.minimumColourDegree_after_deletion S ∅ d hd
  | true =>
    intro v
    have h := G.minimumColourDegree_after_deletion S A d hd v
    change d - 2*S.card ≤ (G.deleteVerticesAndColours S A).colourDegree v
    omega

end UpperProof
end PrescribedRainbowCycles
