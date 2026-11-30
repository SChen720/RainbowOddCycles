module

public import PrescribedRainbowCycles.UpperBounds
/-! PALOMAR MODULE ROLE: Componentwise packing upper bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

namespace PrescribedRainbowCycles
namespace ComponentProof

open TriangleProof
open scoped BigOperators
variable {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : ColouredGraph V C)







/-- Extract a matching before choosing any triangle completion vertices. -/
theorem matching_of_partition
    (G : ColouredGraph V C) (A X B : Finset V) {k : ℕ} (K : ℕ) (hk : 0 < k)
    (e z L r : ℕ) (hAX : A ⊆ X) 
    (hinside : ∀ x ∈ X, k ≤ (G.paletteTo x X).card)
    (hrow : ∀ x ∈ X, L ≤ (G.paletteTo x B).card)
    (hAB : ∀ a ∈ A, B.card ≤ (G.paletteTo a B).card + e)
    (hBA : ∀ b ∈ B, A.card ≤ (G.paletteTo b A).card + e)
    (hextra : (X \ A).card ≤ z)
    (hroom : r + e + 7*K + 2 ≤ L)
    (hA : MatchingProof.matchingThreshold k ≤ A.card)
    (hnum : B.card * (2*(e+z)) < (A.card - MatchingProof.matchingThreshold k + 1)*r) :
    ∃ S : V → Finset V, (∀ x∈X, S x⊆B) ∧
      (∀ x∈X, Set.InjOn (G.colour x) (S x)) ∧
      Nonempty (RainbowMatching (goodGraph G X S K) k) := by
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
  have hbad := badVertices_bound G A X B S K L e (e+z) r hAX hsub hadj hinj
    (fun x hx => by rw [hsize]; exact hrow x hx)
    (fun x hx => by rw [hsize]; exact hAB x hx) hdefect hroom
  have hcard : MatchingProof.matchingThreshold k ≤ (A \ badVertices G A X S K).card := by
    have hsum := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun x => ∃ y ∈ X, G.adj x y ∧
        (goodCandidates G S x y).card < 7*K) A)
    have hbadsmall : (badVertices G A X S K).card ≤ A.card - MatchingProof.matchingThreshold k := by
      by_contra hn
      have hle : A.card - MatchingProof.matchingThreshold k + 1 ≤
          (badVertices G A X S K).card := by omega
      have hh := Nat.mul_le_mul_right r hle
      omega
    change (A \ badVertices G A X S K).card + (badVertices G A X S K).card = A.card at hsum
    omega
  refine ⟨S,hsub,hinj,?_⟩
  apply MatchingProof.rainbow_matching_of_many_high_degree hk
  apply hcard.trans
  apply Finset.card_le_card
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change k ≤ ((goodGraph G X S K).paletteTo x Finset.univ).card
  rw [palette_goodGraph G A X S K hAX hx]
  exact hinside x (hAX (Finset.mem_sdiff.mp hx).1)



omit [Fintype V] in
/-- Complete a vertex-disjoint edge family to rainbow triangles. Base-edge
    colours may repeat between components. -/
theorem packing_of_edge_family {k : ℕ} (hk : 0<k) (l r : Fin k → V)
    (hdis : ∀ i j, i≠j → Disjoint ({l i,r i} : Finset V) {l j,r j})
    (S : Fin k → Finset V) (hsize : ∀ i, 14*k ≤ (S i).card)
    (htri : ∀ i b, b∈S i → IsRainbowTriangle G (l i) (r i) b)
    (hl : ∀ i, Set.InjOn (G.colour (l i)) (S i))
    (hr : ∀ i, Set.InjOn (G.colour (r i)) (S i)) :
    Nonempty (Packing G (fun _ : Fin k => 3)) := by
  classical
  let E := Finset.univ.biUnion (fun i => ({l i,r i} : Finset V))
  let S' := fun i => S i \ E
  have hE : E.card ≤ 2*k := by
    have h := Finset.card_biUnion_le_card_mul Finset.univ
      (fun i => ({l i,r i} : Finset V)) 2 (fun _ _ => (Finset.card_insert_le _ _).trans (by simp))
    simpa [E,Nat.mul_comm] using h
  have hS' : ∀ i, 7*k ≤ (S' i).card := by
    intro i
    have h := Finset.card_le_card (show S i ⊆ S' i ∪ E from by
      intro x hx
      by_cases he : x∈E
      · exact Finset.mem_union_right _ he
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,he⟩))
    have hu := Finset.card_union_le (S' i) E
    have hs := hsize i
    omega
  obtain ⟨b,hb,hpair⟩ := select_good_completions hk S'
    (fun i => G.colour (l i)) (fun i => G.colour (r i))
    (fun i => G.colour (l i) (r i)) hS'
    (fun i => (hl i).mono Finset.sdiff_subset) (fun i => (hr i).mono Finset.sdiff_subset)
  have hbs (i : Fin k) : b i∈S i := (Finset.mem_sdiff.mp (hb i).1).1
  have hout (i j : Fin k) : b i ∉ ({l j,r j} : Finset V) := by
    intro h
    exact (Finset.mem_sdiff.mp (hb i).1).2
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩)
  let cycles (i : Fin k) := triangleCycle G (htri i (b i) (hbs i))
  have hv (i : Fin k) : (cycles i).vertices={l i,r i} ∪ {b i} := by
    rw [triangleCycle_vertices]
    ext x
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  refine ⟨⟨cycles,?_⟩⟩
  intro i j hij
  rw [hv,hv,Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
  exact ⟨⟨hdis i j hij,by simpa using hout j i⟩,
    ⟨by simpa using hout i j,by simpa using (hpair i j hij).1⟩⟩


omit [Fintype V] in
/-- Join matchings inside the two disjoint sides before choosing third
    vertices. No agreement or disjointness of their base colours is needed. -/
theorem packing_of_two_matchings (X Y : Finset V) (S T : V → Finset V)
    {a b : ℕ} (hk : 0<a+b) (hXY : Disjoint X Y)
    (hSi : ∀ x∈X, Set.InjOn (G.colour x) (S x))
    (hTi : ∀ y∈Y, Set.InjOn (G.colour y) (T y))
    (M : RainbowMatching (goodGraph G X S (2*(a+b))) a)
    (N : RainbowMatching (goodGraph G Y T (2*(a+b))) b) :
    Nonempty (Packing G (fun _ : Fin (a+b) => 3)) := by
  classical
  let l := Fin.addCases (motive := fun _ : Fin (a+b) => V) M.left N.left
  let r := Fin.addCases (motive := fun _ : Fin (a+b) => V) M.right N.right
  let C := Fin.addCases (motive := fun _ : Fin (a+b) => Finset V)
    (fun i => goodCandidates G S (M.left i) (M.right i))
    (fun i => goodCandidates G T (N.left i) (N.right i))
  have hMX (i : Fin a) : ({M.left i,M.right i} : Finset V) ⊆ X := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (M.adjacent i).2.1
    · have he := Finset.mem_singleton.mp hx
      rw [he]
      exact (M.adjacent i).2.2.1
  have hNY (i : Fin b) : ({N.left i,N.right i} : Finset V) ⊆ Y := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (N.adjacent i).2.1
    · have he := Finset.mem_singleton.mp hx
      rw [he]
      exact (N.adjacent i).2.2.1
  refine packing_of_edge_family G hk l r ?_ C ?_ ?_ ?_ ?_
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [l,r,Fin.addCases_left]
        exact M.disjoint i j (fun he => hij (congrArg (Fin.castAdd b) he))
      | right j =>
        simp only [l,r,Fin.addCases_left,Fin.addCases_right]
        exact hXY.mono (hMX i) (hNY j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [l,r,Fin.addCases_left,Fin.addCases_right]
        exact hXY.symm.mono (hNY i) (hMX j)
      | right j =>
        simp only [l,r,Fin.addCases_right]
        exact N.disjoint i j (fun he => hij (congrArg (Fin.natAdd a) he))
  · intro i
    induction i using Fin.addCases with
    | left i => have h := (M.adjacent i).2.2.2; simp only [C,Fin.addCases_left]; omega
    | right i => have h := (N.adjacent i).2.2.2; simp only [C,Fin.addCases_right]; omega
  · intro i
    induction i using Fin.addCases with
    | left i => intro x hx; simp only [C,Fin.addCases_left] at hx; simpa only [l,r,Fin.addCases_left] using (Finset.mem_filter.mp hx).2
    | right i => intro x hx; simp only [C,Fin.addCases_right] at hx; simpa only [l,r,Fin.addCases_right] using (Finset.mem_filter.mp hx).2
  · intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [l,C,Fin.addCases_left]
      exact (hSi (M.left i) (M.adjacent i).2.1).mono
        ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
    | right i =>
      simp only [l,C,Fin.addCases_right]
      exact (hTi (N.left i) (N.adjacent i).2.1).mono
        ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
  · intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [r,C,Fin.addCases_left]
      exact (hSi (M.right i) (M.adjacent i).2.2.1).mono
        ((Finset.filter_subset _ _).trans Finset.inter_subset_right)
    | right i =>
      simp only [r,C,Fin.addCases_right]
      exact (hTi (N.right i) (N.adjacent i).2.2.1).mono
        ((Finset.filter_subset _ _).trans Finset.inter_subset_right)

/-- A finite bound on all matching thresholds up to `k`; monotonicity of the
    sunflower formula is not needed. -/
def allMatchingThreshold (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k+1), MatchingProof.matchingThreshold j

/-- Every required matching threshold occurs in the finite sum. -/
theorem matchingThreshold_le_all {j k : ℕ} (hj : j≤k) :
    MatchingProof.matchingThreshold j ≤ allMatchingThreshold k := by
  apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
  exact Finset.mem_range.mpr (by omega)

/-- Componentwise triangle packing from stability at the sharp colour-degree threshold. -/
theorem component_packing_of_stable_pair
    (G : ColouredGraph V C) (A B : Finset V) {k : ℕ} (hk : 0 < k) (e : ℕ)
    (hmin : G.MinimumColourDegreeAtLeast ((Fintype.card V+k+1)/2))
    (hdis : Disjoint A B)
    (hAs : Fintype.card V ≤ 2*A.card+2*e)
    (hBs : Fintype.card V ≤ 2*B.card+2*e)
    (hAB : ∀ a ∈ A, B.card ≤ (G.paletteTo a B).card+e)
    (hBA : ∀ b ∈ B, A.card ≤ (G.paletteTo b A).card+e)
    (herr : 1000*e ≤ Fintype.card V)
    (hlarge : 100000*(allMatchingThreshold k+k+1) ≤ Fintype.card V) :
    Nonempty (Packing G (fun _ : Fin k => 3)) := by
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
  have hfinish (A' B' W : Finset V) (p : ℕ) (hpk : p≤k)
      (hAW : A'⊆W) (hinside : ∀ w∈W, p ≤ (G.paletteTo w W).card)
      (hA' : n ≤ 2*A'.card+2*e)
      (hAB' : ∀ a∈A', B'.card ≤ (G.paletteTo a B').card+e)
      (hBA' : ∀ b∈B', A'.card ≤ (G.paletteTo b A').card+e)
      (hWrow : ∀ w∈W, L ≤ (G.paletteTo w B').card)
      (hWextra : (W\A').card ≤ 2*e) :
      ∃ S : V → Finset V, (∀ x∈W, S x⊆B') ∧
        (∀ x∈W, Set.InjOn (G.colour x) (S x)) ∧
        Nonempty (RainbowMatching (goodGraph G W S (2*k)) p) := by
    by_cases hp : p=0
    · subst p
      refine ⟨fun _ => ∅,by simp,by simp,?_⟩
      exact ⟨{
        left := fun i => Fin.elim0 i
        right := fun i => Fin.elim0 i
        adjacent := fun i => Fin.elim0 i
        disjoint := fun i => Fin.elim0 i
        colours_injective := fun i => Fin.elim0 i }⟩
    have hmp := matchingThreshold_le_all hpk
    have hnlarge : 100000*(MatchingProof.matchingThreshold p+k+1) ≤ n := by
      change 100000*(allMatchingThreshold k+k+1) ≤ n at hlarge
      omega
    apply matching_of_partition G A' W B' (2*k) (by omega) e (2*e) L (n/6) hAW hinside
      hWrow hAB' hBA' hWextra
    · dsimp [L,n]; omega
    · change 1000*e ≤ n at herr
      omega
    · have hBn : B'.card ≤ n := Finset.card_le_univ _
      have hnpos : 0<n := by dsimp [n]; omega
      have hAroom : n ≤ 3*(A'.card-MatchingProof.matchingThreshold p+1) := by
        change 1000*e ≤ n at herr
        omega
      have hrroom : n ≤ 7*(n/6) := by dsimp [n]; omega
      have hprod := Nat.mul_le_mul hAroom hrroom
      have hprodE := Nat.mul_le_mul_left n herr
      have hprodB := Nat.mul_le_mul_right (6*e) hBn
      change 1000*e ≤ n at herr
      change n*(1000*e) ≤ n*n at hprodE
      nlinarith
  let D := (n+k+1)/2
  let a := min k (D-Y.card)
  let b := k-a
  have ha : a≤k := Nat.min_le_left _ _
  have hb : b≤k := Nat.sub_le _ _
  have hab : a+b=k := by omega
  have hXYcover (w : V) : w∈X ∨ w∈Y := by
    by_cases hw : w∈X
    · exact Or.inl hw
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hw⟩)
  have hinsideX : ∀ w∈X, a ≤ (G.paletteTo w X).card := by
    intro w _
    have h := colourDegree_le_palette_add_cover G w X Y (fun v _ => hXYcover v)
    have hm := hmin w
    change D ≤ G.colourDegree w at hm
    have haD : a ≤ D-Y.card := Nat.min_le_right _ _
    omega
  have hinsideY : ∀ w∈Y, b ≤ (G.paletteTo w Y).card := by
    intro w _
    have h := colourDegree_le_palette_add_cover G w Y X (fun v _ => (hXYcover v).symm)
    have hm := hmin w
    change D ≤ G.colourDegree w at hm
    have hD : n+k ≤ 2*D := by dsimp [D]; omega
    dsimp [a,b] at *
    omega
  obtain ⟨S,hS,hSi,⟨M⟩⟩ := hfinish A B X a ha hAX hinsideX hAs hAB hBA hrowX hxextra
  obtain ⟨T,hT,hTi,⟨N⟩⟩ := hfinish B A Y b hb hBY hinsideY hBs hBA hAB hrowY hyextra
  have M' : RainbowMatching (goodGraph G X S (2*(a+b))) a := by simpa only [hab] using M
  have N' : RainbowMatching (goodGraph G Y T (2*(a+b))) b := by simpa only [hab] using N
  have hp := packing_of_two_matchings G X Y S T (by omega) hXY hSi hTi M' N'
  rw [hab] at hp
  exact hp

/-- Explicit threshold for the componentwise triangle packing theorem proved
    here by the two-side stability argument. -/
def componentTriangleThreshold (k : ℕ) : ℕ :=
  stabilityThreshold (6*k) 10000+3*k+100000*(allMatchingThreshold k+k+1)

/-- Componentwise rainbow triangle packing at the manuscript's sharp degree
    threshold, for sufficiently large order. This supplies the required
    specialization without assuming the external LNT theorem. -/
theorem component_triangle_packing {k : ℕ} (hk : 0 < k)
    (hlarge : componentTriangleThreshold k ≤ Fintype.card V)
    (hmin : G.MinimumColourDegreeAtLeast ((Fintype.card V+k+1)/2)) :
    Nonempty (Packing G (fun _ : Fin k => 3)) := by
  classical
  by_contra hnone
  obtain ⟨r,hrk,S,Q,hS,hQ,hfree⟩ := triangle_free_remainder (G := G) hk (by rintro ⟨P,_⟩; exact hnone ⟨P⟩)
  let W := {x : V // x ∉ S}
  let H := G.deleteVerticesAndColours S Q
  let n := Fintype.card V
  let h := Fintype.card W
  have horder : h + S.card = n := card_after_deletion S
  have hhn : h ≤ n := by omega
  have hHmin (x : W) : h ≤ 2*H.colourDegree x + 2*(6*k) := by
    have hd := G.minimumColourDegree_after_deletion S Q ((n+k+1)/2) hmin x
    change (n+k+1)/2-(S.card+Q.card) ≤ H.colourDegree x at hd
    omega
  have hHlarge : stabilityThreshold (6*k) 10000 ≤ h := by
    change stabilityThreshold (6*k) 10000+3*k+
      100000*(allMatchingThreshold k+k+1) ≤ n at hlarge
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
  have hnlarge : 100000*(allMatchingThreshold k+k+1) ≤ n := by
    change stabilityThreshold (6*k) 10000+3*k+
      100000*(allMatchingThreshold k+k+1) ≤ n at hlarge
    exact (Nat.le_add_left _ _).trans hlarge
  have he : 1000*e ≤ n := by dsimp [e]; omega
  exact hnone (component_packing_of_stable_pair G A B hk e hmin hdis hAs hBs hAB hBA he hnlarge)

end ComponentProof

/-- The original componentwise prescribed-length upper bound. -/
theorem componentwiseUpperBoundGoal : Unformalized.ComponentwiseUpperBoundGoal.{u,v} := by
  intro k hk lengths hℓ
  refine ⟨UpperProof.assemblyThreshold lengths+ComponentProof.componentTriangleThreshold k,?_⟩
  intro V C _ _ _ G hn hd
  obtain ⟨P⟩ := ComponentProof.component_triangle_packing G hk (by omega) hd
  have hdhalf : G.MinimumColourDegreeAtLeast (Fintype.card V/2) := by
    intro x
    have hh := hd x
    omega
  obtain ⟨Q,_⟩ := UpperProof.assemble_prescribed_cycles false lengths hℓ hdhalf (by omega) P (by simp)
  exact ⟨Q⟩

end PrescribedRainbowCycles
