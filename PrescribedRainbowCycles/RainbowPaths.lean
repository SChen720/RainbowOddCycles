module

public import PrescribedRainbowCycles.GlobalTrianglePacking
/-! PALOMAR MODULE ROLE: Rainbow path constructions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

namespace PrescribedRainbowCycles
namespace BridgeProof

variable {V : Type u} {C : Type v} {G : ColouredGraph V C}

/-- A simple rainbow path with `n` edges, hence `n+1` vertices. -/
structure RainbowPath (G : ColouredGraph V C) (n : ℕ) where
  vertex : Fin (n+1) → V
  injective : Function.Injective vertex
  adjacent : ∀ i : Fin n, G.adj (vertex i.castSucc) (vertex i.succ)
  colours_injective : Function.Injective (fun i : Fin n =>
    G.colour (vertex i.castSucc) (vertex i.succ))

variable {n : ℕ}

def pathVertices [DecidableEq V] (P : RainbowPath G n) : Finset V := Finset.univ.image P.vertex
def pathColours [DecidableEq C] (P : RainbowPath G n) : Finset C :=
  Finset.univ.image (fun i : Fin n => G.colour (P.vertex i.castSucc) (P.vertex i.succ))
def first (P : RainbowPath G n) : V := P.vertex 0
def last (P : RainbowPath G n) : V := P.vertex (Fin.last n)

/-- Cardinalities of the path vertex and edge-colour sets. -/
theorem path_card [DecidableEq V] [DecidableEq C] (P : RainbowPath G n) :
    (pathVertices P).card = n+1 ∧ (pathColours P).card = n := by
  constructor
  · simpa [pathVertices] using Finset.card_image_of_injective Finset.univ P.injective
  · simpa [pathColours] using Finset.card_image_of_injective Finset.univ P.colours_injective

/-- Append one unused vertex along an edge with an unused colour. -/
def append [DecidableEq V] [DecidableEq C] (P : RainbowPath G n) (x : V)
    (hx : x ∉ pathVertices P) (ha : G.adj (last P) x)
    (hc : G.colour (last P) x ∉ pathColours P) : RainbowPath G (n+1) where
  vertex := Fin.snoc (α := fun _ => V) P.vertex x
  injective := Fin.snoc_injective_of_injective P.injective (by
    rintro ⟨i,hi⟩
    exact hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))
  adjacent := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, last] using ha
    | cast i => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using P.adjacent i
  colours_injective := by
    have he : (fun i : Fin (n+1) => G.colour (Fin.snoc (α := fun _ => V) P.vertex x i.castSucc)
        (Fin.snoc (α := fun _ => V) P.vertex x i.succ)) = Fin.snoc (α := fun _ => C)
          (fun i : Fin n => G.colour (P.vertex i.castSucc) (P.vertex i.succ))
          (G.colour (last P) x) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, last]
      | cast i => simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [he]
    exact Fin.snoc_injective_of_injective P.colours_injective (by
      rintro ⟨i,hi⟩
      exact hc (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))

/-- A one-vertex path. -/
def singleton (v : V) : RainbowPath G 0 where
  vertex := fun _ => v
  injective := by intro i j _; exact Fin.ext (by omega)
  adjacent := fun i => Fin.elim0 i
  colours_injective := fun i => Fin.elim0 i

/-- Vertex and colour sets, first and last vertices after appending. -/
theorem append_data [DecidableEq V] [DecidableEq C] (P : RainbowPath G n) (x : V)
    (hx : x ∉ pathVertices P) (ha : G.adj (last P) x)
    (hc : G.colour (last P) x ∉ pathColours P) :
    first (append P x hx ha hc) = first P ∧ last (append P x hx ha hc) = x ∧
    pathVertices (append P x hx ha hc) = insert x (pathVertices P) ∧
    pathColours (append P x hx ha hc) = insert (G.colour (last P) x) (pathColours P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Fin.snoc_castSucc (α := fun _ => V) x P.vertex 0
  · exact Fin.snoc_last (α := fun _ => V) x P.vertex
  · ext y
    simp only [pathVertices, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.lastCases with
      | last => exact Or.inl (Fin.snoc_last (α := fun _ => V) _ _)
      | cast i => exact Or.inr ⟨i,(Fin.snoc_castSucc (α := fun _ => V) _ _ _).symm⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨Fin.last _,Fin.snoc_last (α := fun _ => V) _ _⟩
      · exact ⟨i.castSucc,Fin.snoc_castSucc (α := fun _ => V) _ _ _⟩
  · ext c
    simp only [pathColours, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.lastCases with
      | last => left; simp only [append, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, last]
      | cast i => right; refine ⟨i,?_⟩; simp only [append, Fin.succ_castSucc, Fin.snoc_castSucc]
    · rintro (rfl | ⟨i,rfl⟩)
      · refine ⟨Fin.last _,?_⟩; simp only [append, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, last]
      · refine ⟨i.castSucc,?_⟩; simp only [append, Fin.succ_castSucc, Fin.snoc_castSucc]

/-- Close a rainbow path by an edge of a new colour. -/
def close [DecidableEq C] (P : RainbowPath G n) (hlen : 3 ≤ n+1)
    (ha : G.adj (last P) (first P))
    (hc : G.colour (last P) (first P) ∉ pathColours P) : RainbowCycle G (n+1) where
  length_ge_three := hlen
  vertex := P.vertex
  vertex_injective := P.injective
  adjacent := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa only [finRotate_last, last, first] using ha
    | cast i => simpa only [show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt] using P.adjacent i
  colours_injective := by
    have he : (fun i => G.colour (P.vertex i) (P.vertex (finRotate (n+1) i))) =
        Fin.snoc (α := fun _ => C)
          (fun i : Fin n => G.colour (P.vertex i.castSucc) (P.vertex i.succ))
          (G.colour (last P) (first P)) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp only [finRotate_last, Fin.snoc_last, last, first]
      | cast i => simp only [Fin.snoc_castSucc,
          show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    rw [he]
    exact Fin.snoc_injective_of_injective P.colours_injective (by
      rintro ⟨i,hi⟩
      exact hc (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))

/-- Inserting a new common neighbour of the path ends produces the intended
    cycle whenever its two new colours avoid the path and each other. -/
theorem cycle_of_two_edge_extension [DecidableEq V] [DecidableEq C]
    (P : RainbowPath G n) (hlen : 1 ≤ n) (x : V)
    (hx : x ∉ pathVertices P) (h₁ : G.adj (last P) x) (h₂ : G.adj x (first P))
    (hc₁ : G.colour (last P) x ∉ pathColours P)
    (hc₂ : G.colour x (first P) ∉ pathColours P)
    (hne : G.colour x (first P) ≠ G.colour (last P) x) :
    Nonempty (RainbowCycle G (n+2)) := by
  let Q := append P x hx h₁ hc₁
  have hd := append_data P x hx h₁ hc₁
  apply Nonempty.intro
  apply close Q (by omega)
  · simpa only [Q,hd.1,hd.2.1] using h₂
  · simp only [Q,hd.1,hd.2.1,hd.2.2.2,Finset.mem_insert,not_or]
    exact ⟨hne,hc₂⟩

/-- Colours separating `y` from `v` through the spoke set `X`. -/
def sigmaColours [DecidableEq V] [DecidableEq C] (G : ColouredGraph V C)
    (v : V) (X : Finset V) (y : V) : Finset C :=
  (X.filter (fun x => G.adj x y ∧ G.colour x y ≠ G.colour v x)).image (fun x => G.colour x y)

/-- Manuscript path-separation: the only required uniqueness is for spoke
    colours actually used on the path. No edge-minimality is assumed. -/
theorem path_separation [DecidableEq V] [DecidableEq C]
    (P : RainbowPath G n) (hn : 1 ≤ n) (X : Finset V)
    (hX : ∀ x ∈ X, G.adj (first P) x)
    (hunique : ∀ x ∈ X, ∀ y ∈ X, G.colour (first P) x = G.colour (first P) y →
      G.colour (first P) x ∈ pathColours P → x=y)
    (hfree : ¬ Nonempty (RainbowCycle G (n+2))) :
    (sigmaColours G (first P) X (last P)).card ≤ 3*(n+2) := by
  classical
  let U := X.filter (fun x => G.colour (first P) x ∈ pathColours P)
  have hUi : Set.InjOn (G.colour (first P)) U := by
    intro x hx y hy he
    exact hunique x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 he
      (Finset.mem_filter.mp hx).2
  have hUc : U.card ≤ n := by
    rw [← Finset.card_image_of_injOn hUi]
    apply le_trans _ (path_card P).2.le
    apply Finset.card_le_card
    rintro c hc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.mem_filter.mp hx).2
  let f := fun x => G.colour x (last P)
  have hcover : sigmaColours G (first P) X (last P) ⊆
      (pathVertices P).image f ∪ pathColours P ∪ U.image f := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hxX,hxy,hneq⟩ := Finset.mem_filter.mp hx
    by_cases hxP : x ∈ pathVertices P
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f hxP))
    by_cases hcP : G.colour x (last P) ∈ pathColours P
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hcP)
    by_cases hvP : G.colour (first P) x ∈ pathColours P
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hxX,hvP⟩))
    exfalso
    apply hfree
    apply cycle_of_two_edge_extension P hn x hxP (G.adj_symm hxy) (G.adj_symm (hX x hxX))
    · simpa only [G.colour_symm (G.adj_symm hxy)] using hcP
    · simpa only [G.colour_symm (G.adj_symm (hX x hxX))] using hvP
    · simpa only [G.colour_symm (G.adj_symm hxy),G.colour_symm (G.adj_symm (hX x hxX))]
        using Ne.symm hneq
  have h₁ := Finset.card_le_card hcover
  have h₂ := Finset.card_union_le ((pathVertices P).image f ∪ pathColours P) (U.image f)
  have h₃ := Finset.card_union_le ((pathVertices P).image f) (pathColours P)
  have h₄ := Finset.card_image_le (s := pathVertices P) (f := f)
  have h₅ := Finset.card_image_le (s := U) (f := f)
  have hcard := path_card P
  omega

/-- Endpoints of paths with specified length, start, and forbidden sets. -/
def endpoints [Fintype V] [DecidableEq V] [DecidableEq C] (G : ColouredGraph V C)
    (v : V) (n : ℕ) (F : Finset V) (Γ : Finset C) : Finset V :=
  Finset.univ.filter (fun y => ∃ P : RainbowPath G n, first P=v ∧ last P=y ∧
    Disjoint (pathVertices P) F ∧ Disjoint (pathColours P) Γ)

/-- Extending any fixed permissible path gives a quantitative endpoint bound. -/
theorem endpoints_extension [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : RainbowPath G n) (F : Finset V) (Γ : Finset C)
    (hF : Disjoint (pathVertices P) F) (hΓ : Disjoint (pathColours P) Γ) :
    G.colourDegree (last P) ≤ (endpoints G (first P) (n+1) F Γ).card +
      F.card+Γ.card+2*n+1 := by
  classical
  let T := (Finset.univ \ (pathVertices P ∪ F)).filter (fun x =>
    G.adj (last P) x ∧ G.colour (last P) x ∉ Γ ∪ pathColours P)
  have hT : T ⊆ endpoints G (first P) (n+1) F Γ := by
    intro x hx
    obtain ⟨hxV,ha,hc⟩ := Finset.mem_filter.mp hx
    have hx' := Finset.mem_sdiff.mp hxV
    have hxP : x ∉ pathVertices P := fun h => hx'.2 (Finset.mem_union_left _ h)
    have hxF : x ∉ F := fun h => hx'.2 (Finset.mem_union_right _ h)
    have hcP : G.colour (last P) x ∉ pathColours P := fun h => hc (Finset.mem_union_right _ h)
    have hcΓ : G.colour (last P) x ∉ Γ := fun h => hc (Finset.mem_union_left _ h)
    let Q := append P x hxP ha hcP
    have hd := append_data P x hxP ha hcP
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Q,hd.1,hd.2.1,?_,?_⟩
    · change Disjoint (pathVertices (append P x hxP ha hcP)) F
      rw [hd.2.2.1,Finset.disjoint_insert_left]
      exact ⟨hxF,hF⟩
    · change Disjoint (pathColours (append P x hxP ha hcP)) Γ
      rw [hd.2.2.2,Finset.disjoint_insert_left]
      exact ⟨hcΓ,hΓ⟩
  have hpal : G.paletteTo (last P) (Finset.univ \ (pathVertices P ∪ F)) \ (Γ ∪ pathColours P) ⊆
      T.image (G.colour (last P)) := by
    intro c hc
    obtain ⟨hcV,hcΓ⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨x,hx,ha,he⟩ := (G.mem_paletteTo _ _ _).mp hcV
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,ha,by rwa [he]⟩,he⟩
  have h₁ := G.colour_degree_after_vertices_and_colours (last P) (pathVertices P ∪ F) (Γ ∪ pathColours P)
  have h₂ := (Finset.card_le_card hpal).trans (Finset.card_image_le.trans (Finset.card_le_card hT))
  have h₃ := Finset.card_union_le (pathVertices P) F
  have h₄ := Finset.card_union_le Γ (pathColours P)
  have h₅ := path_card P
  omega


/-- A permissible rainbow path exists while the elementary greedy losses
    remain below the minimum colour degree. -/
theorem endpoints_nonempty [Fintype V] [DecidableEq V] [DecidableEq C]
    (v : V) (F : Finset V) (Γ : Finset C) (d n : ℕ)
    (hd : G.MinimumColourDegreeAtLeast d) (hv : v ∉ F)
    (hlarge : F.card+Γ.card+2*n < d) :
    (endpoints G v n F Γ).Nonempty := by
  classical
  induction n with
  | zero =>
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, singleton v, rfl, rfl, ?_, ?_⟩⟩
      · simpa [pathVertices, singleton] using hv
      · simp [pathColours]
  | succ n ih =>
      obtain ⟨y,hy⟩ := ih (by omega)
      obtain ⟨P,hPv,hPy,hPF,hPΓ⟩ := (Finset.mem_filter.mp hy).2
      have he := endpoints_extension P F Γ hPF hPΓ
      rw [hPv,hPy] at he
      have hyD := hd y
      apply Finset.card_pos.mp
      omega

/-- Endpoint abundance after avoiding vertices and colours; lengths count edges. -/
theorem endpoints_card [Fintype V] [DecidableEq V] [DecidableEq C]
    (v : V) (F : Finset V) (Γ : Finset C) (d n : ℕ)
    (hd : G.MinimumColourDegreeAtLeast d) (hv : v ∉ F)
    (hlarge : F.card+Γ.card+2*n < d) :
    d ≤ (endpoints G v (n+1) F Γ).card + F.card+Γ.card+2*n+1 := by
  obtain ⟨y,hy⟩ := endpoints_nonempty v F Γ d n hd hv hlarge
  obtain ⟨P,hPv,hPy,hPF,hPΓ⟩ := (Finset.mem_filter.mp hy).2
  have he := endpoints_extension P F Γ hPF hPΓ
  rw [hPv,hPy] at he
  exact (hd y).trans he


/-- Prepend a new vertex using a new colour. -/
def prepend [DecidableEq V] [DecidableEq C] (P : RainbowPath G n) (x : V)
    (hx : x ∉ pathVertices P) (ha : G.adj x (first P))
    (hc : G.colour x (first P) ∉ pathColours P) : RainbowPath G (n+1) where
  vertex := Fin.cons (α := fun _ => V) x P.vertex
  injective := Fin.cons_injective_of_injective (by
    rintro ⟨i,hi⟩
    exact hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)) P.injective
  adjacent := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,first] using ha
    · simpa only [Fin.castSucc_succ,Fin.cons_succ] using P.adjacent i
  colours_injective := by
    have he : (fun i : Fin (n+1) => G.colour (Fin.cons (α := fun _ => V) x P.vertex i.castSucc)
        (Fin.cons (α := fun _ => V) x P.vertex i.succ)) =
      Fin.cons (α := fun _ => C) (G.colour x (first P))
        (fun i : Fin n => G.colour (P.vertex i.castSucc) (P.vertex i.succ)) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,first]
      · simp only [Fin.castSucc_succ,Fin.cons_succ]
    rw [he]
    exact Fin.cons_injective_of_injective (by
      rintro ⟨i,hi⟩
      exact hc (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)) P.colours_injective


/-- The exact data of a path after prepending a vertex. -/
theorem prepend_data [DecidableEq V] [DecidableEq C] (P : RainbowPath G n) (x : V)
    (hx : x ∉ pathVertices P) (ha : G.adj x (first P))
    (hc : G.colour x (first P) ∉ pathColours P) :
    first (prepend P x hx ha hc)=x ∧ last (prepend P x hx ha hc)=last P ∧
    pathVertices (prepend P x hx ha hc)=insert x (pathVertices P) ∧
    pathColours (prepend P x hx ha hc)=insert (G.colour x (first P)) (pathColours P) := by
  refine ⟨rfl,?_,?_,?_⟩
  · exact Fin.cons_succ (α := fun _ => V) x P.vertex (Fin.last n)
  · ext y
    simp only [pathVertices,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Or.inl rfl
      · exact Or.inr ⟨i,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
  · ext c
    simp only [pathColours,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · left; rfl
      · right; refine ⟨i,?_⟩
        simp only [prepend,Fin.castSucc_succ,Fin.cons_succ]
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · refine ⟨i.succ,?_⟩
        simp only [prepend,Fin.castSucc_succ,Fin.cons_succ]


/-- Extending outside a prescribed set costs its internal colour-degree,
    rather than its number of vertices. -/
theorem endpoints_extension_outside [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : RainbowPath G n) (F W : Finset V) (Γ : Finset C)
    (hF : Disjoint (pathVertices P) F) (hΓ : Disjoint (pathColours P) Γ) :
    G.colourDegree (last P) ≤ ((endpoints G (first P) (n+1) F Γ) \ W).card +
      (G.paletteTo (last P) W).card + F.card+Γ.card+2*n+1 := by
  classical
  let B := Γ ∪ pathColours P ∪ G.paletteTo (last P) W
  let T := (Finset.univ \ (pathVertices P ∪ F)).filter (fun x =>
    G.adj (last P) x ∧ G.colour (last P) x ∉ B)
  have hT : T ⊆ endpoints G (first P) (n+1) F Γ \ W := by
    intro x hx
    obtain ⟨hxV,ha,hc⟩ := Finset.mem_filter.mp hx
    have hx' := Finset.mem_sdiff.mp hxV
    have hxP : x ∉ pathVertices P := fun h => hx'.2 (Finset.mem_union_left _ h)
    have hxF : x ∉ F := fun h => hx'.2 (Finset.mem_union_right _ h)
    have hcP : G.colour (last P) x ∉ pathColours P := fun h =>
      hc (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hcΓ : G.colour (last P) x ∉ Γ := fun h =>
      hc (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hxW : x ∉ W := fun h => hc (Finset.mem_union_right _
      ((G.mem_paletteTo _ _ _).mpr ⟨x,h,ha,rfl⟩))
    have hd := append_data P x hxP ha hcP
    refine Finset.mem_sdiff.mpr ⟨?_,hxW⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,append P x hxP ha hcP,hd.1,hd.2.1,?_,?_⟩
    · rw [hd.2.2.1,Finset.disjoint_insert_left]
      exact ⟨hxF,hF⟩
    · rw [hd.2.2.2,Finset.disjoint_insert_left]
      exact ⟨hcΓ,hΓ⟩
  have hpal : G.paletteTo (last P) (Finset.univ \ (pathVertices P ∪ F)) \ B ⊆
      T.image (G.colour (last P)) := by
    intro c hc
    obtain ⟨hcV,hcB⟩ := Finset.mem_sdiff.mp hc
    obtain ⟨x,hx,ha,he⟩ := (G.mem_paletteTo _ _ _).mp hcV
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,ha,by rwa [he]⟩,he⟩
  have h₁ := G.colour_degree_after_vertices_and_colours (last P) (pathVertices P ∪ F) B
  have h₂ := (Finset.card_le_card hpal).trans (Finset.card_image_le.trans (Finset.card_le_card hT))
  have h₃ := Finset.card_union_le (pathVertices P) F
  have h₄ := Finset.card_union_le Γ (pathColours P)
  have h₅ := Finset.card_union_le (Γ ∪ pathColours P) (G.paletteTo (last P) W)
  have h₆ := path_card P
  dsimp only [B] at h₁ h₂
  omega


/-- Prepending an edge transports an entire endpoint set while shrinking its
    forbidden sets. All vertex and colour freshness conditions are explicit. -/
theorem endpoints_prepend [Fintype V] [DecidableEq V] [DecidableEq C]
    (u v : V) (n : ℕ) (F F' : Finset V) (Γ Γ' : Finset C)
    (ha : G.adj v u) (hvF : v ∈ F) (hvF' : v ∉ F') (hF : F' ⊆ F)
    (hc : G.colour v u ∈ Γ) (hc' : G.colour v u ∉ Γ') (hΓ : Γ' ⊆ Γ) :
    endpoints G u n F Γ ⊆ endpoints G v (n+1) F' Γ' := by
  intro y hy
  obtain ⟨P,hPu,hPy,hPF,hPΓ⟩ := (Finset.mem_filter.mp hy).2
  have hvP : v ∉ pathVertices P := fun h => Finset.disjoint_left.mp hPF h hvF
  have haP : G.adj v (first P) := by rwa [hPu]
  have hcP : G.colour v (first P) ∉ pathColours P := by
    rw [hPu]
    exact fun h => Finset.disjoint_left.mp hPΓ h hc
  have hd := prepend_data P v hvP haP hcP
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,prepend P v hvP haP hcP,hd.1,
    hd.2.1.trans hPy,?_,?_⟩
  · rw [hd.2.2.1,Finset.disjoint_insert_left]
    exact ⟨hvF',hPF.mono_right hF⟩
  · rw [hd.2.2.2,Finset.disjoint_insert_left,hPu]
    exact ⟨hc',hPΓ.mono_right hΓ⟩

end BridgeProof
end PrescribedRainbowCycles
