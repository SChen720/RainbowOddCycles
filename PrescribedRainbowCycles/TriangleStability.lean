module

public import PrescribedRainbowCycles.RainbowMatching
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
/-! PALOMAR MODULE ROLE: Triangle stability estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

namespace PrescribedRainbowCycles
namespace TriangleProof

variable {V : Type u} {C : Type v} (G : ColouredGraph V C)

/-- A triangle with three distinct edge colours, in cyclic order. -/
def IsRainbowTriangle (x y z : V) : Prop :=
  G.adj x y ∧ G.adj y z ∧ G.adj z x ∧
  G.colour x y ≠ G.colour y z ∧ G.colour y z ≠ G.colour z x ∧
  G.colour x y ≠ G.colour z x

/-- Converts a concrete rainbow triangle to the project's cycle type. -/
def triangleCycle {x y z : V} (h : IsRainbowTriangle G x y z) : RainbowCycle G 3 where
  length_ge_three := by omega
  vertex := ![x, y, z]
  vertex_injective := by
    have hxy : x ≠ y := fun e => G.adj_irrefl y (e ▸ h.1)
    have hyz : y ≠ z := fun e => G.adj_irrefl z (e ▸ h.2.1)
    have hzx : z ≠ x := fun e => G.adj_irrefl x (e ▸ h.2.2.1)
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  adjacent := by
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
  colours_injective := by
    have hc (i : Fin 3) :
        G.colour (![x, y, z] i) (![x, y, z] (finRotate 3 i)) =
          ![G.colour x y, G.colour y z, G.colour z x] i := by
      fin_cases i <;> rfl
    intro i j he
    dsimp only at he
    rw [hc, hc] at he
    fin_cases i <;> fin_cases j <;> simp_all [IsRainbowTriangle]

/-- In a triangle without three distinct colours, two distinct spokes force
    the third edge to have one of the spoke colours. -/
theorem triangle_colour_cases
    (hfree : ¬ Nonempty (RainbowCycle G 3)) {v x y : V}
    (hvx : G.adj v x) (hvy : G.adj v y) (hxy : G.adj x y)
    (hne : G.colour v x ≠ G.colour v y) :
    G.colour x y = G.colour v x ∨ G.colour x y = G.colour v y := by
  by_contra hn
  push Not at hn
  apply hfree
  apply Nonempty.intro
  apply triangleCycle G (x := v) (y := x) (z := y)
  exact ⟨hvx, hxy, G.adj_symm hvy, Ne.symm hn.1,
    by simpa only [G.colour_symm (G.adj_symm hvy)] using hn.2,
    by simpa only [G.colour_symm (G.adj_symm hvy)] using hne⟩

/-- Delete one undirected edge, preserving all other edge colours. -/
def eraseEdge (x y : V) : ColouredGraph V C where
  adj a b := G.adj a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)
  adj_symm := by intro a b h; exact ⟨G.adj_symm h.1, by tauto, by tauto⟩
  adj_irrefl := by intro a h; exact G.adj_irrefl a h.1
  colour := G.colour
  colour_symm := by intro a b h; exact G.colour_symm h.1

/-- Each edge has a colour appearing only once at at least one endpoint.
    This follows from minimum-degree-preserving edge minimization below. -/
def ColourReduced : Prop :=
  ∀ x y, G.adj x y →
    (∀ z, G.adj x z → G.colour x z = G.colour x y → z = y) ∨
    (∀ z, G.adj y z → G.colour y z = G.colour y x → z = x)

variable [Fintype V] [DecidableEq V] [DecidableEq C]

/-- An edge repeated in colour at both ends can be deleted with no loss of
    colour-degree, at any vertex. -/
theorem palette_erase_repeated {x y a b : V} (hxy : G.adj x y)
    (hxa : G.adj x a) (hax : a ≠ y) (hca : G.colour x a = G.colour x y)
    (hyb : G.adj y b) (hby : b ≠ x) (hcb : G.colour y b = G.colour y x)
    (v : V) :
    (eraseEdge G x y).paletteTo v Finset.univ = G.paletteTo v Finset.univ := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨w, hw, hadj, he⟩ := ((eraseEdge G x y).mem_paletteTo _ _ _).mp hc
    exact (G.mem_paletteTo _ _ _).mpr ⟨w, hw, hadj.1, he⟩
  · intro hc
    obtain ⟨w, hw, hadj, he⟩ := (G.mem_paletteTo _ _ _).mp hc
    apply ((eraseEdge G x y).mem_paletteTo _ _ _).mpr
    have hne : x ≠ y := fun e => G.adj_irrefl y (e ▸ hxy)
    by_cases h₁ : v = x ∧ w = y
    · rcases h₁ with ⟨rfl, rfl⟩
      exact ⟨a, Finset.mem_univ _, ⟨hxa, by tauto, by tauto⟩, hca.trans he⟩
    by_cases h₂ : v = y ∧ w = x
    · rcases h₂ with ⟨rfl, rfl⟩
      exact ⟨b, Finset.mem_univ _, ⟨hyb, by tauto, by tauto⟩, hcb.trans he⟩
    exact ⟨w, hw, ⟨hadj, h₁, h₂⟩, he⟩

/-- A spanning subgraph with exactly the same palette at every vertex and
    the colour-reduced property exists. This minimization is finite. -/
theorem exists_colourReduced :
    ∃ F : ColouredGraph V C, F.colour = G.colour ∧
      (∀ x y, F.adj x y → G.adj x y) ∧
      (∀ x, F.paletteTo x Finset.univ = G.paletteTo x Finset.univ) ∧
      ColourReduced F := by
  classical
  let arcs (H : ColouredGraph V C) :=
    Finset.univ.filter (fun p : V × V => H.adj p.1 p.2)
  induction hn : (arcs G).card using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hr : ColourReduced G
    · exact ⟨G, rfl, fun _ _ h => h, fun _ => rfl, hr⟩
    unfold ColourReduced at hr
    push Not at hr
    obtain ⟨x, y, hxy, hx, hy⟩ := hr
    obtain ⟨a, hxa, hca, hay⟩ := hx
    obtain ⟨b, hyb, hcb, hbx⟩ := hy
    let F := eraseEdge G x y
    have hsub : arcs F ⊆ arcs G := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    have hlt : (arcs F).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsub, ?_⟩
      intro he
      have hm : (x, y) ∈ arcs F := he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      exact (Finset.mem_filter.mp hm).2.2.1 ⟨rfl, rfl⟩
    obtain ⟨H, hc, hs, hp, hr⟩ := ih _ hlt F rfl
    refine ⟨H, hc, fun a b h => (hs a b h).1, ?_, hr⟩
    intro v
    exact (hp v).trans (palette_erase_repeated G hxy hxa hay hca hyb hbx hcb v)

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
/-- Colour-reduced graphs have no monochromatic triangle. -/
theorem no_monochromatic_triangle (hr : ColourReduced G) {x y z : V}
    (hxy : G.adj x y) (hyz : G.adj y z) (hzx : G.adj z x)
    (h₁ : G.colour x y = G.colour y z)
    (h₂ : G.colour y z = G.colour z x) : False := by
  rcases hr x y hxy with hx | hy
  · have he := hx z (G.adj_symm hzx)
      ((G.colour_symm (G.adj_symm hzx)).trans (h₁.trans h₂).symm)
    exact G.adj_irrefl y (he ▸ hyz)
  · have he := hy z hyz (h₁.symm.trans (G.colour_symm hxy))
    exact G.adj_irrefl x (he ▸ hzx)

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
/-- The middle edge of a monochromatic path with four distinct vertices
    would repeat its colour at both ends. -/
theorem no_monochromatic_path (hr : ColourReduced G) {a b c d : V}
    (hab : G.adj a b) (hbc : G.adj b c) (hcd : G.adj c d)
    (hac : a ≠ c) (hbd : b ≠ d)
    (h₁ : G.colour a b = G.colour b c)
    (h₂ : G.colour b c = G.colour c d) : False := by
  rcases hr b c hbc with hb | hc
  · exact hac (hb a (G.adj_symm hab) ((G.colour_symm (G.adj_symm hab)).trans h₁))
  · exact hbd (hc d hcd (h₂.symm.trans (G.colour_symm hbc))).symm

omit [Fintype V] in
/-- Select one neighbour of each colour into a prescribed vertex set. -/
theorem exists_palette_representatives (v : V) (W : Finset V) :
    ∃ S : Finset V, S ⊆ W ∧ (∀ x ∈ S, G.adj v x) ∧
      Set.InjOn (G.colour v) S ∧ S.card = (G.paletteTo v W).card := by
  classical
  let P := G.paletteTo v W
  have hex (c : P) : ∃ x ∈ W, G.adj v x ∧ G.colour v x = c.val :=
    (G.mem_paletteTo v W c.val).mp c.property
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact (hf a).2.2.symm.trans ((congrArg (G.colour v) he).trans (hf b).2.2)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hf c).1
  · intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hf c).2.1
  · intro x hx y hy he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    have hab : a = b := Subtype.ext ((hf a).2.2.symm.trans (he.trans (hf b).2.2))
    exact congrArg f hab
  · rw [Finset.card_image_of_injective _ hinj]
    simp [P]

/-- The total indegree and outdegree of any relation on a finite set agree. -/
theorem sum_in_eq_sum_out {α : Type*} (S : Finset α) (r : α → α → Prop)
    [DecidableRel r] :
    (∑ x ∈ S, (S.filter (fun y => r y x)).card) =
      ∑ x ∈ S, (S.filter (r x)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- Some vertex has outdegree at most indegree in any nonempty finite relation. -/
theorem exists_out_le_in {α : Type*} (S : Finset α) (r : α → α → Prop)
    [DecidableRel r] (hne : S.Nonempty) :
    ∃ x ∈ S, (S.filter (r x)).card ≤ (S.filter (fun y => r y x)).card := by
  by_contra hn
  push Not at hn
  have hlt := Finset.sum_lt_sum_of_nonempty hne hn
  have he := sum_in_eq_sum_out S r
  omega

/-- The monochromatic neighbourhood in one specified colour. -/
def monoNeighbours (v : V) (c : C) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => G.adj v w ∧ G.colour v w = c)

omit [DecidableEq V] in
/-- A nonempty finite graph attains its maximum monochromatic degree, even
    when the ambient colour type is infinite. -/
theorem exists_max_mono {a b : V} (hab : G.adj a b) :
    ∃ v c, (monoNeighbours G v c).Nonempty ∧
      ∀ x d, (monoNeighbours G x d).card ≤ (monoNeighbours G v c).card := by
  classical
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p => (monoNeighbours G p.1 (G.colour p.1 p.2)).card)
    ⟨(a,b), Finset.mem_univ _⟩
  refine ⟨p.1, G.colour p.1 p.2, ?_, ?_⟩
  · have hpos : 0 < (monoNeighbours G a (G.colour a b)).card := by
      apply Finset.card_pos.mpr
      exact ⟨b, by simp [monoNeighbours, hab]⟩
    exact Finset.card_pos.mp (lt_of_lt_of_le hpos (hp (a,b) (Finset.mem_univ _)))
  · intro x d
    by_cases he : (monoNeighbours G x d).Nonempty
    · obtain ⟨y, hy⟩ := he
      have hc : G.colour x y = d := (Finset.mem_filter.mp hy).2.2
      simpa only [hc] using hp (x,y) (Finset.mem_univ _)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.zero_le]

/-- In the maximum monochromatic-star setup, every edge from a different
    coloured neighbour to the star leaves has the neighbour's spoke colour. -/
theorem max_mono_cross_colour (hr : ColourReduced G)
    (hfree : ¬ Nonempty (RainbowCycle G 3)) {v x u : V} {c : C}
    (hm : ∀ a d, (monoNeighbours G a d).card ≤ (monoNeighbours G v c).card)
    (hvx : G.adj v x) (hcx : G.colour v x ≠ c)
    (hu : u ∈ monoNeighbours G v c) (hxu : G.adj x u) :
    G.colour x u = G.colour v x := by
  classical
  have hvu := (Finset.mem_filter.mp hu).2.1
  have hcu := (Finset.mem_filter.mp hu).2.2
  rcases triangle_colour_cases G hfree hvx hvu hxu (hcu ▸ hcx) with h | h
  · exact h
  exfalso
  have huc : G.colour u x = c := (G.colour_symm (G.adj_symm hxu)).trans (h.trans hcu)
  have huv : G.colour u v = c := (G.colour_symm (G.adj_symm hvu)).trans hcu
  have hvne : v ≠ x := fun e => G.adj_irrefl x (e ▸ hvx)
  rcases hr v u hvu with huniq | huniq
  · have hsmall : (monoNeighbours G v c).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact (huniq a ha'.1 (ha'.2.trans hcu.symm)).trans
        (huniq b hb'.1 (hb'.2.trans hcu.symm)).symm
    have hpair : ({v,x} : Finset V) ⊆ monoNeighbours G u c := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp [monoNeighbours, G.adj_symm hvu, huv]
      · simp [monoNeighbours, G.adj_symm hxu, huc]
    have hlarge := Finset.card_le_card hpair
    have hmax := hm u c
    rw [Finset.card_pair hvne] at hlarge
    omega
  · exact hvne (huniq x (G.adj_symm hxu) (huc.trans huv.symm)).symm

/-- Select all spoke colours except one specified occurring colour. -/
theorem exists_other_colour_reps {v : V} {c : C}
    (hu : (monoNeighbours G v c).Nonempty) :
    ∃ X : Finset V, (∀ x ∈ X, G.adj v x ∧ G.colour v x ≠ c) ∧
      Set.InjOn (G.colour v) X ∧ X.card + 1 = G.colourDegree v := by
  classical
  let W := Finset.univ.filter (fun x => G.colour v x ≠ c)
  have hp : G.paletteTo v W = (G.paletteTo v Finset.univ).erase c := by
    ext d
    simp only [G.mem_paletteTo, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, W]
    constructor
    · rintro ⟨x, hxc, hxa, hxd⟩
      exact ⟨by intro he; exact hxc (hxd.trans he), x, hxa, hxd⟩
    · rintro ⟨hdc, x, hxa, hxd⟩
      exact ⟨x, fun he => hdc (hxd.symm.trans he), hxa, hxd⟩
  obtain ⟨X, hXW, hXa, hXi, hXc⟩ := exists_palette_representatives G v W
  refine ⟨X, fun x hx => ⟨hXa x hx, (Finset.mem_filter.mp (hXW hx)).2⟩, hXi, ?_⟩
  rw [hXc, hp]
  apply Finset.card_erase_add_one
  obtain ⟨u, hu⟩ := hu
  exact (G.mem_paletteTo _ _ _).mpr
    ⟨u, Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩

/-- The local averaging step in Li's theorem. At a maximum monochromatic
    star whose centre sees at least two colours, some vertex has colour-degree
    sum with the centre at most the order of the graph. -/
theorem max_mono_degree_sum (hr : ColourReduced G)
    (hfree : ¬ Nonempty (RainbowCycle G 3)) {v : V} {c : C}
    (hu : (monoNeighbours G v c).Nonempty)
    (hm : ∀ a d, (monoNeighbours G a d).card ≤ (monoNeighbours G v c).card)
    (hd : 2 ≤ G.colourDegree v) :
    ∃ x, G.colourDegree x + G.colourDegree v ≤ Fintype.card V := by
  classical
  obtain ⟨X, hXa, hXi, hXcard⟩ := exists_other_colour_reps G hu
  let U := monoNeighbours G v c
  let Y := Finset.univ \ insert v (U ∪ X)
  have hvX : v ∉ X := fun hv => G.adj_irrefl v (hXa v hv).1
  have hvU : v ∉ U := by simp [U, monoNeighbours, G.adj_irrefl]
  have hdis : Disjoint U X := by
    apply Finset.disjoint_left.mpr
    intro a ha hx
    exact (hXa a hx).2 (Finset.mem_filter.mp ha).2.2
  have hcard : Y.card + (U.card + X.card + 1) = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (insert v (U ∪ X)))
    rw [Finset.card_univ, Finset.card_insert_of_notMem (by simp [hvU, hvX]),
      Finset.card_union_of_disjoint hdis] at h
    exact h
  let r (x y : V) := G.adj x y ∧ G.colour x y = G.colour v y
  obtain ⟨x, hx, hxavg⟩ := exists_out_le_in X r
    (Finset.card_pos.mp (by omega))
  have hvx := (hXa x hx).1
  have hin : (X.filter (fun y => r y x)).card + 1 ≤ U.card := by
    have hs : insert v (X.filter (fun y => r y x)) ⊆
        monoNeighbours G x (G.colour v x) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp [monoNeighbours, G.adj_symm hvx, G.colour_symm (G.adj_symm hvx)]
      · have ha := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.adj_symm ha.1,
          (G.colour_symm (G.adj_symm ha.1)).trans ha.2⟩
    have hc := (Finset.card_le_card hs).trans (hm x (G.colour v x))
    rw [Finset.card_insert_of_notMem (by simp [hvX])] at hc
    exact hc
  have hp : G.paletteTo x Finset.univ ⊆
      insert (G.colour v x) ((X.filter (r x)).image (G.colour x) ∪ G.paletteTo x Y) := by
    intro d hd
    obtain ⟨w, _, hxw, hcw⟩ := (G.mem_paletteTo _ _ _).mp hd
    by_cases hwY : w ∈ Y
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        ((G.mem_paletteTo _ _ _).mpr ⟨w, hwY, hxw, hcw⟩))
    have hw : w = v ∨ w ∈ U ∨ w ∈ X := by
      simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_union, not_not] at hwY
      exact hwY
    rcases hw with rfl | hwU | hwX
    · exact Finset.mem_insert.mpr (Or.inl
        (hcw.symm.trans (G.colour_symm hxw)))
    · exact Finset.mem_insert.mpr (Or.inl (hcw.symm.trans
        (max_mono_cross_colour G hr hfree hm hvx (hXa x hx).2 hwU hxw)))
    · have hne : G.colour v x ≠ G.colour v w := by
        intro he
        have he' := hXi hx hwX he
        exact G.adj_irrefl w (he' ▸ hxw)
      rcases triangle_colour_cases G hfree hvx (hXa w hwX).1 hxw hne with he | he
      · exact Finset.mem_insert.mpr (Or.inl (hcw.symm.trans he))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwX, hxw, he⟩, hcw⟩))
  have hpbound : G.colourDegree x ≤ 1 + (X.filter (r x)).card + Y.card := by
    have h₁ := Finset.card_le_card hp
    have h₂ := Finset.card_insert_le (G.colour v x)
      ((X.filter (r x)).image (G.colour x) ∪ G.paletteTo x Y)
    have h₃ := Finset.card_union_le ((X.filter (r x)).image (G.colour x)) (G.paletteTo x Y)
    have h₄ := Finset.card_image_le (s := X.filter (r x)) (f := G.colour x)
    have h₅ := G.paletteTo_card_le x Y
    unfold ColouredGraph.colourDegree
    omega
  exact ⟨x, by omega⟩

/-- Li's rainbow-triangle threshold, proved here from finite edge reduction
    and the maximum monochromatic-star argument. The nonempty hypothesis
    excludes the vacuous minimum-degree assertion on the empty graph. -/
theorem rainbow_triangle_of_min_colour_degree [Nonempty V]
    (hmin : ∀ x, Fintype.card V < 2 * G.colourDegree x) :
    Nonempty (RainbowCycle G 3) := by
  classical
  by_contra hfree
  obtain ⟨F, hc, hs, hp, hr⟩ := exists_colourReduced G
  have hdeg (x : V) : F.colourDegree x = G.colourDegree x :=
    congrArg Finset.card (hp x)
  have hminF (x : V) : Fintype.card V < 2 * F.colourDegree x := by
    rw [hdeg]; exact hmin x
  have hfreeF : ¬ Nonempty (RainbowCycle F 3) := by
    rintro ⟨R⟩
    apply hfree
    exact ⟨{ R with
      adjacent := fun i => hs _ _ (R.adjacent i)
      colours_injective := by simpa only [hc] using R.colours_injective }⟩
  let a : V := Classical.arbitrary V
  have hpos : 0 < (F.paletteTo a Finset.univ).card := by
    have h := hminF a
    change Fintype.card V < 2 * (F.paletteTo a Finset.univ).card at h
    omega
  obtain ⟨c, hcP⟩ := Finset.card_pos.mp hpos
  obtain ⟨b, _, hab, _⟩ := (F.mem_paletteTo _ _ _).mp hcP
  have hne : a ≠ b := fun e => F.adj_irrefl b (e ▸ hab)
  have hn : 2 ≤ Fintype.card V := by
    have h := Finset.card_le_card (Finset.subset_univ ({a,b} : Finset V))
    simpa [Finset.card_pair hne] using h
  obtain ⟨v, d, hu, hm⟩ := exists_max_mono F hab
  obtain ⟨x, hx⟩ := max_mono_degree_sum F hr hfreeF hu hm (by
    have h := hminF v; omega)
  have hx' := hminF x
  have hv' := hminF v
  omega

/-- Quantitative crossing estimate in the stability argument: the selected
    spoke neighbours send at most `2t` edges per vertex to the maximum
    monochromatic neighbourhood, on average. -/
theorem max_mono_cross_count (hr : ColourReduced G)
    (hfree : ¬ Nonempty (RainbowCycle G 3)) {v : V} {c : C}
    (hu : (monoNeighbours G v c).Nonempty)
    (hm : ∀ a d, (monoNeighbours G a d).card ≤ (monoNeighbours G v c).card)
    (t : ℕ) (hmin : ∀ x, Fintype.card V ≤ 2 * G.colourDegree x + 2 * t) :
    ∃ X : Finset V, (∀ x ∈ X, G.adj v x ∧ G.colour v x ≠ c) ∧
      Set.InjOn (G.colour v) X ∧ X.card + 1 = G.colourDegree v ∧
      (∑ x ∈ X, ((monoNeighbours G v c).filter (G.adj x)).card) ≤ 2 * t * X.card := by
  classical
  obtain ⟨X, hXa, hXi, hXcard⟩ := exists_other_colour_reps G hu
  let U := monoNeighbours G v c
  let Y := Finset.univ \ insert v (U ∪ X)
  have hvX : v ∉ X := fun hv => G.adj_irrefl v (hXa v hv).1
  have hvU : v ∉ U := by simp [U, monoNeighbours, G.adj_irrefl]
  have hdis : Disjoint U X := by
    apply Finset.disjoint_left.mpr
    intro a ha hx
    exact (hXa a hx).2 (Finset.mem_filter.mp ha).2.2
  have hcard : Y.card + (U.card + X.card + 1) = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (insert v (U ∪ X)))
    rw [Finset.card_univ, Finset.card_insert_of_notMem (by simp [hvU, hvX]),
      Finset.card_union_of_disjoint hdis] at h
    exact h
  let r (x y : V) := G.adj x y ∧ G.colour x y = G.colour v y
  have hlocal (x : V) (hx : x ∈ X) :
      (X.filter (fun y => r y x)).card + (U.filter (G.adj x)).card ≤
        (X.filter (r x)).card + 2 * t := by
    have hvx := (hXa x hx).1
    have hin : (X.filter (fun y => r y x)).card + (U.filter (G.adj x)).card + 1 ≤ U.card := by
      have hs : insert v ((X.filter (fun y => r y x)) ∪ (U.filter (G.adj x))) ⊆
          monoNeighbours G x (G.colour v x) := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simp [monoNeighbours, G.adj_symm hvx, G.colour_symm (G.adj_symm hvx)]
        · rcases Finset.mem_union.mp ha with ha | ha
          · have ha := (Finset.mem_filter.mp ha).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.adj_symm ha.1,
              (G.colour_symm (G.adj_symm ha.1)).trans ha.2⟩
          · have ha := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2,
              max_mono_cross_colour G hr hfree hm hvx (hXa x hx).2 ha.1 ha.2⟩
      have hc := (Finset.card_le_card hs).trans (hm x (G.colour v x))
      rw [Finset.card_insert_of_notMem (by simp [hvX, hvU]),
        Finset.card_union_of_disjoint (hdis.symm.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))] at hc
      exact hc
    have hp : G.paletteTo x Finset.univ ⊆
        insert (G.colour v x) ((X.filter (r x)).image (G.colour x) ∪ G.paletteTo x Y) := by
      intro d hd
      obtain ⟨w, _, hxw, hcw⟩ := (G.mem_paletteTo _ _ _).mp hd
      by_cases hwY : w ∈ Y
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          ((G.mem_paletteTo _ _ _).mpr ⟨w, hwY, hxw, hcw⟩))
      have hw : w = v ∨ w ∈ U ∨ w ∈ X := by
        simp only [Y, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_union, not_not] at hwY
        exact hwY
      rcases hw with rfl | hwU | hwX
      · exact Finset.mem_insert.mpr (Or.inl
          (hcw.symm.trans (G.colour_symm hxw)))
      · exact Finset.mem_insert.mpr (Or.inl (hcw.symm.trans
          (max_mono_cross_colour G hr hfree hm hvx (hXa x hx).2 hwU hxw)))
      · have hne : G.colour v x ≠ G.colour v w := by
          intro he
          have he' := hXi hx hwX he
          exact G.adj_irrefl w (he' ▸ hxw)
        rcases triangle_colour_cases G hfree hvx (hXa w hwX).1 hxw hne with he | he
        · exact Finset.mem_insert.mpr (Or.inl (hcw.symm.trans he))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hwX, hxw, he⟩, hcw⟩))
    have hpbound : G.colourDegree x ≤ 1 + (X.filter (r x)).card + Y.card := by
      have h₁ := Finset.card_le_card hp
      have h₂ := Finset.card_insert_le (G.colour v x)
        ((X.filter (r x)).image (G.colour x) ∪ G.paletteTo x Y)
      have h₃ := Finset.card_union_le ((X.filter (r x)).image (G.colour x)) (G.paletteTo x Y)
      have h₄ := Finset.card_image_le (s := X.filter (r x)) (f := G.colour x)
      have h₅ := G.paletteTo_card_le x Y
      unfold ColouredGraph.colourDegree
      omega
    have hxmin := hmin x
    have hvmin := hmin v
    omega
  refine ⟨X, hXa, hXi, hXcard, ?_⟩
  have hsum := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
  rw [sum_in_eq_sum_out X r] at hsum
  simpa only [Nat.mul_comm] using (Nat.le_of_add_le_add_left hsum)

/-- The induced coloured graph on a finite vertex set. -/
def induce (S : Finset V) : ColouredGraph {x : V // x ∈ S} C where
  adj x y := G.adj x.val y.val
  adj_symm := by intro x y h; exact G.adj_symm h
  adj_irrefl x := G.adj_irrefl x.val
  colour x y := G.colour x.val y.val
  colour_symm := by intro x y h; exact G.colour_symm h

omit [Fintype V] [DecidableEq V] in
/-- Induced colour-degree is exactly the palette into the inducing set. -/
theorem palette_induce (S : Finset V) (v : S) :
    (induce G S).paletteTo v Finset.univ = G.paletteTo v.val S := by
  classical
  ext c
  rw [(induce G S).mem_paletteTo, G.mem_paletteTo]
  constructor
  · rintro ⟨w, _, ha, hc⟩
    exact ⟨w.val, w.property, ha, hc⟩
  · rintro ⟨w, hw, ha, hc⟩
    exact ⟨⟨w,hw⟩, Finset.mem_univ _, ha, hc⟩

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
/-- Double counting the edges between two vertex sets. -/
theorem sum_cross_degrees (A B : Finset V) :
    (∑ a ∈ A, (B.filter (G.adj a)).card) =
      ∑ b ∈ B, (A.filter (G.adj b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  have he : G.adj a b ↔ G.adj b a := ⟨fun h => G.adj_symm h, fun h => G.adj_symm h⟩
  simp only [he]

/-- Finite Markov bound for integer-valued weights. -/
theorem card_large_weights {α : Type*} (S : Finset α) (f : α → ℕ) (q : ℕ) :
    (S.filter (fun x => q < f x)).card * (q + 1) ≤ ∑ x ∈ S, f x := by
  classical
  calc
    _ = ∑ _x ∈ S.filter (fun x => q < f x), (q + 1) := by simp
    _ ≤ ∑ x ∈ S.filter (fun x => q < f x), f x :=
      Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

omit [DecidableEq V] in
/-- A cover of the neighbours outside `A` bounds the colour loss. -/
theorem colourDegree_le_palette_add_cover (x : V) (A T : Finset V)
    (hcover : ∀ y, G.adj x y → y ∈ A ∨ y ∈ T) :
    G.colourDegree x ≤ (G.paletteTo x A).card + T.card := by
  classical
  have hs : G.paletteTo x Finset.univ ⊆
      G.paletteTo x A ∪ T.image (G.colour x) := by
    intro c hc
    obtain ⟨y, _, ha, he⟩ := (G.mem_paletteTo _ _ _).mp hc
    rcases hcover y ha with hy | hy
    · exact Finset.mem_union_left _ ((G.mem_paletteTo _ _ _).mpr ⟨y, hy, ha, he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, he⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

/-- The manuscript's explicit quadratic maximum monochromatic-degree bound.
    Its square-root consequence needs no unproved triangle-existence theorem. -/
theorem max_mono_quadratic (hr : ColourReduced G)
    (hfree : ¬ Nonempty (RainbowCycle G 3)) {v : V} {c : C}
    (hu : (monoNeighbours G v c).Nonempty)
    (hm : ∀ a d, (monoNeighbours G a d).card ≤ (monoNeighbours G v c).card)
    (t : ℕ) (hmin : ∀ x, Fintype.card V ≤ 2 * G.colourDegree x + 2 * t) :
    (monoNeighbours G v c).card ^ 2 ≤
      (8 * t + 4) * (monoNeighbours G v c).card + 32 * t * Fintype.card V := by
  classical
  obtain ⟨X, hXa, hXi, hXcard, hcross⟩ := max_mono_cross_count G hr hfree hu hm t hmin
  let U := monoNeighbours G v c
  let R := U.card
  let Y := Finset.univ \ insert v (U ∪ X)
  let D := U.filter (fun u => R / 4 < (X.filter (G.adj u)).card)
  let W := U \ D
  have hvX : v ∉ X := fun hv => G.adj_irrefl v (hXa v hv).1
  have hvU : v ∉ U := by simp [U, monoNeighbours, G.adj_irrefl]
  have hdis : Disjoint U X := by
    apply Finset.disjoint_left.mpr
    intro a ha hx
    exact (hXa a hx).2 (Finset.mem_filter.mp ha).2.2
  have hcard : Y.card + R + G.colourDegree v = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (insert v (U ∪ X)))
    rw [Finset.card_univ, Finset.card_insert_of_notMem (by simp [hvU, hvX]),
      Finset.card_union_of_disjoint hdis] at h
    change Y.card + (R + X.card + 1) = Fintype.card V at h
    omega
  have hD : D.card * (R / 4 + 1) ≤ 2 * t * Fintype.card V := by
    have h := card_large_weights U (fun u => (X.filter (G.adj u)).card) (R / 4)
    rw [sum_cross_degrees] at h
    have hXm : X.card ≤ Fintype.card V := Finset.card_le_univ X
    exact h.trans (hcross.trans (Nat.mul_le_mul_left _ hXm))
  have hDR : D.card * R ≤ 8 * t * Fintype.card V := by
    have hR4 : R ≤ 4 * (R / 4 + 1) := by omega
    nlinarith [Nat.mul_le_mul_left D.card hR4]
  have hR : R ≤ 8 * t + 4 + 4 * D.card := by
    by_contra hbig
    have hWpos : 0 < W.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
        (fun u => R / 4 < (X.filter (G.adj u)).card) U)
      change W.card + D.card = R at h
      omega
    let : Nonempty W := (Finset.card_pos.mp hWpos).to_subtype
    have hFmin (u : W) : Fintype.card W < 2 * (induce G W).colourDegree u := by
      have huW := Finset.mem_sdiff.mp u.property
      have hux : (X.filter (G.adj u.val)).card ≤ R / 4 := by
        by_contra hn
        exact huW.2 (Finset.mem_filter.mpr ⟨huW.1, by omega⟩)
      let T := insert v ((X.filter (G.adj u.val)) ∪ Y ∪ D)
      have hc : G.colourDegree u.val ≤ (G.paletteTo u.val W).card + T.card := by
        apply colourDegree_le_palette_add_cover
        intro y hadj
        by_cases hyW : y ∈ W
        · exact Or.inl hyW
        apply Or.inr
        by_cases hyv : y = v
        · subst y; exact Finset.mem_insert_self _ _
        apply Finset.mem_insert_of_mem
        by_cases hyU : y ∈ U
        · have hyD : y ∈ D := by
            by_contra hn
            exact hyW (Finset.mem_sdiff.mpr ⟨hyU, hn⟩)
          exact Finset.mem_union_right _ hyD
        by_cases hyX : y ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hyX, hadj⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (by simp [Y, hyv, hyU, hyX]))
      have hTc : T.card ≤ R / 4 + Y.card + D.card + 1 := by
        have h₁ := Finset.card_insert_le v ((X.filter (G.adj u.val)) ∪ Y ∪ D)
        have h₂ := Finset.card_union_le ((X.filter (G.adj u.val)) ∪ Y) D
        have h₃ := Finset.card_union_le (X.filter (G.adj u.val)) Y
        dsimp [T]
        omega
      have hdeg : (induce G W).colourDegree u = (G.paletteTo u.val W).card :=
        congrArg Finset.card (palette_induce G W u)
      have hmW : Fintype.card W ≤ R := by
        simpa only [Fintype.card_coe] using Finset.card_le_card (Finset.sdiff_subset : W ⊆ U)
      have hmu := hmin u.val
      have hmv := hmin v
      omega
    obtain ⟨Q⟩ := rainbow_triangle_of_min_colour_degree (induce G W) hFmin
    apply hfree
    exact ⟨{
      length_ge_three := Q.length_ge_three
      vertex := fun i => (Q.vertex i).val
      vertex_injective := fun i j he => Q.vertex_injective (Subtype.ext he)
      adjacent := Q.adjacent
      colours_injective := Q.colours_injective }⟩
  change R ^ 2 ≤ (8 * t + 4) * R + 32 * t * Fintype.card V
  nlinarith [Nat.mul_le_mul_right R hR]

/-- Ordered triples spanning triangles; each unordered triangle contributes six. -/
def triangleTriples : Finset (V × V × V) :=
  Finset.univ.filter (fun p => G.adj p.1 p.2.1 ∧ G.adj p.2.1 p.2.2 ∧ G.adj p.2.2 p.1)

/-- A bound on ordered triangles from a bound on monochromatic degrees. -/
theorem triangleTriples_card_le (hfree : ¬ Nonempty (RainbowCycle G 3))
    (R : ℕ) (hm : ∀ x c, (monoNeighbours G x c).card ≤ R) :
    (triangleTriples G).card ≤ 3 * R * Fintype.card V ^ 2 := by
  classical
  let M : Finset (V × V × V) := Finset.univ.biUnion fun x : V =>
    Finset.univ.biUnion fun y : V =>
      (monoNeighbours G x (G.colour x y)).image (fun z => (x,y,z))
  let rot (p : V × V × V) := (p.2.1,p.2.2,p.1)
  have hM : M.card ≤ Fintype.card V * (Fintype.card V * R) := by
    apply (Finset.card_biUnion_le_card_mul _ _ (Fintype.card V * R) ?_).trans_eq
      (by simp)
    intro x hx
    apply (Finset.card_biUnion_le_card_mul _ _ R ?_).trans_eq (by simp)
    intro y hy
    exact Finset.card_image_le.trans (hm x (G.colour x y))
  have hmem {x y z : V} (hxz : G.adj x z) (hc : G.colour x z = G.colour x y) :
      (x,y,z) ∈ M := by
    apply Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨z, by simp [monoNeighbours, hxz, hc], rfl⟩
  have hs : triangleTriples G ⊆ M ∪ M.image rot ∪ M.image (rot ∘ rot) := by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨hxy, hyz, hzx⟩ := (Finset.mem_filter.mp ht).2
    have hc : G.colour x y = G.colour y z ∨ G.colour y z = G.colour z x ∨
        G.colour x y = G.colour z x := by
      by_contra hn
      push Not at hn
      exact hfree ⟨triangleCycle G ⟨hxy, hyz, hzx, hn.1, hn.2.1, hn.2.2⟩⟩
    rcases hc with he | he | he
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(y,z,x), hmem (G.adj_symm hxy) ((G.colour_symm (G.adj_symm hxy)).trans he), rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(z,x,y), hmem (G.adj_symm hyz) ((G.colour_symm (G.adj_symm hyz)).trans he), rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (hmem (G.adj_symm hzx) ((G.colour_symm (G.adj_symm hzx)).trans he.symm)))
  have h₁ := Finset.card_le_card hs
  have h₂ := Finset.card_union_le (M ∪ M.image rot) (M.image (rot ∘ rot))
  have h₃ := Finset.card_union_le M (M.image rot)
  have h₄ := Finset.card_image_le (s := M) (f := rot)
  have h₅ := Finset.card_image_le (s := M) (f := rot ∘ rot)
  nlinarith

/-- An explicit uniform form of the sublinear monochromatic-degree estimate:
    for fixed `t,q`, sufficiently large order gives `q R ≤ m`. -/
theorem max_mono_uniform (hr : ColourReduced G)
    (hfree : ¬ Nonempty (RainbowCycle G 3)) {v : V} {c : C}
    (hu : (monoNeighbours G v c).Nonempty)
    (hm : ∀ a d, (monoNeighbours G a d).card ≤ (monoNeighbours G v c).card)
    (t q : ℕ) (hmin : ∀ x, Fintype.card V ≤ 2 * G.colourDegree x + 2 * t)
    (hn : (40 * t + 4) * q ^ 2 ≤ Fintype.card V) :
    q * (monoNeighbours G v c).card ≤ Fintype.card V := by
  have hquad := max_mono_quadratic G hr hfree hu hm t hmin
  have hRm : (monoNeighbours G v c).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have hsq : (monoNeighbours G v c).card ^ 2 ≤ (40 * t + 4) * Fintype.card V := by
    nlinarith [Nat.mul_le_mul_left (8*t+4) hRm]
  have h₁ := Nat.mul_le_mul_left (q^2) hsq
  have h₂ := Nat.mul_le_mul_right (Fintype.card V) hn
  nlinarith

/-- Ordinary neighbourhood and common neighbourhood, used only for counting. -/
def neighbours (x : V) : Finset V := Finset.univ.filter (G.adj x)
def commonNeighbours (x y : V) : Finset V := neighbours G x ∩ neighbours G y
/-- Twice the number of triangles through a specified vertex. -/
def triangleIncidence (x : V) : ℕ :=
  ∑ y ∈ neighbours G x, (commonNeighbours G x y).card
/-- Ordered adjacent vertex pairs. -/
def directedEdges : Finset (V × V) := Finset.univ.filter (fun p => G.adj p.1 p.2)

omit [DecidableEq C] in
/-- The sum of the vertex triangle incidences counts all ordered triangles. -/
theorem sum_triangleIncidence :
    (∑ x : V, triangleIncidence G x) = (triangleTriples G).card := by
  classical
  have hsym (x z : V) : G.adj x z ↔ G.adj z x := ⟨fun h => G.adj_symm h, fun h => G.adj_symm h⟩
  simp only [triangleIncidence, neighbours, commonNeighbours, triangleTriples,
    Finset.card_eq_sum_ones, Finset.filter_inter, Finset.univ_inter,
    Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : G.adj x y
  · simp only [hxy, ite_true, true_and]
    apply Finset.sum_congr rfl
    intro z hz
    have hzx := hsym x z
    by_cases hyz : G.adj y z <;> by_cases hxz : G.adj x z <;> simp_all
  · simp [hxy]

omit [DecidableEq V] [DecidableEq C] in
/-- Sum an arbitrary weight on ordered edges by its first endpoint. -/
theorem sum_directedEdges (w : V × V → ℕ) :
    (∑ p ∈ directedEdges G, w p) = ∑ x : V, ∑ y ∈ neighbours G x, w (x,y) := by
  simp only [directedEdges, neighbours, Finset.sum_filter, Fintype.sum_prod_type]

omit [DecidableEq V] in
/-- The near-half colour-degree bound supplies quadratically many edges. -/
theorem dense_directedEdges (t : ℕ)
    (hmin : ∀ x, Fintype.card V ≤ 2 * G.colourDegree x + 2*t)
    (hn : 4*t ≤ Fintype.card V) :
    Fintype.card V ^ 2 ≤ 4 * (directedEdges G).card := by
  classical
  have hc (x : V) : G.colourDegree x ≤ (neighbours G x).card :=
    Finset.card_image_le
  have hp (x : V) : Fintype.card V ≤ 2 * (neighbours G x).card + 2*t := by
    have := hmin x; have := hc x; omega
  have he : (directedEdges G).card = ∑ x : V, (neighbours G x).card := by
    simpa using sum_directedEdges G (fun _ => 1)
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset V)) => hp x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← he] at hs
  nlinarith [Nat.mul_le_mul_right (Fintype.card V) hn]

/-- Weighted averaging selects an edge with few common neighbours and few
    triangles through either endpoint. This replaces the paper's exceptional
    vertex/edge union bound with an equivalent finite counting argument. -/
theorem exists_low_triangle_edge (t R : ℕ)
    (hmin : ∀ x, Fintype.card V ≤ 2 * G.colourDegree x + 2*t)
    (hn : 4*t ≤ Fintype.card V) (hnpos : 0 < Fintype.card V)
    (htri : (triangleTriples G).card ≤ 3 * R * Fintype.card V ^ 2) :
    ∃ x y, G.adj x y ∧ triangleIncidence G x ≤ 36*R*Fintype.card V ∧
      triangleIncidence G y ≤ 36*R*Fintype.card V ∧
      (commonNeighbours G x y).card ≤ 36*R := by
  classical
  let n := Fintype.card V
  let T := (triangleTriples G).card
  let E := directedEdges G
  let cost (p : V × V) := triangleIncidence G p.1 + triangleIncidence G p.2 +
    n * (commonNeighbours G p.1 p.2).card
  have hleft : (∑ p ∈ E, triangleIncidence G p.1) ≤ n*T := by
    have h := Finset.sum_le_sum_of_subset (f := fun p : V × V => triangleIncidence G p.1)
      (Finset.subset_univ E)
    simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Finset.mul_sum, sum_triangleIncidence] using h
  have hright : (∑ p ∈ E, triangleIncidence G p.2) ≤ n*T := by
    have h := Finset.sum_le_sum_of_subset (f := fun p : V × V => triangleIncidence G p.2)
      (Finset.subset_univ E)
    simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      sum_triangleIncidence] using h
  have hcommon : (∑ p ∈ E, n * (commonNeighbours G p.1 p.2).card) = n*T := by
    rw [sum_directedEdges]
    simp only [← Finset.mul_sum]
    exact congrArg (n * ·) (sum_triangleIncidence G)
  have hsum : (∑ p ∈ E, cost p) ≤ 3*n*T := by
    simp only [cost, Finset.sum_add_distrib]
    nlinarith only [hleft, hright, hcommon]
  have hdense : n^2 ≤ 4*E.card := dense_directedEdges G t hmin hn
  have hsum' : (∑ p ∈ E, cost p) ≤ E.card * (36*R*n) := by
    have h₁ := Nat.mul_le_mul_left (3*n) htri
    have h₂ := Nat.mul_le_mul_left (9*R*n) hdense
    dsimp [n,T] at hsum ⊢
    nlinarith
  have hEnonempty : E.Nonempty := Finset.card_pos.mp (by nlinarith)
  have hex : ∃ p ∈ E, cost p ≤ 36*R*n := by
    by_contra hn
    push Not at hn
    have hlt := Finset.sum_lt_sum_of_nonempty hEnonempty hn
    simp only [Finset.sum_const, smul_eq_mul] at hlt
    omega
  obtain ⟨⟨x,y⟩, hxy, hc⟩ := hex
  refine ⟨x,y,(Finset.mem_filter.mp hxy).2, ?_, ?_, ?_⟩
  · dsimp [cost, n] at hc; omega
  · dsimp [cost, n] at hc; omega
  · dsimp [cost] at hc
    change 0 < n at hnpos
    nlinarith

omit [DecidableEq C] in
/-- Every internal ordered edge of a vertex's neighbourhood is a triangle
    incidence through that vertex. -/
theorem internal_degrees_le_incidence (x : V) (A : Finset V)
    (hA : A ⊆ neighbours G x) :
    (∑ a ∈ A, (A.filter (G.adj a)).card) ≤ triangleIncidence G x := by
  classical
  have hle (a : V) (_ha : a ∈ A) : (A.filter (G.adj a)).card ≤
      (commonNeighbours G x a).card := by
    apply Finset.card_le_card
    intro b hb
    exact Finset.mem_inter.mpr ⟨hA (Finset.mem_filter.mp hb).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩⟩
  exact (Finset.sum_le_sum hle).trans (Finset.sum_le_sum_of_subset hA)

/-- Prune one difference of neighbourhoods using a triangle-incidence bound. -/
theorem prune_neighbourhood (x y : V) (t R q : ℕ) (hq : 0 < q)
    (hmin : Fintype.card V ≤ 2 * G.colourDegree x + 2*t)
    (htri : triangleIncidence G x ≤ 36*R*Fintype.card V)
    (hcommon : (commonNeighbours G x y).card ≤ 36*R) :
    ∃ A : Finset V, A ⊆ neighbours G x \ neighbours G y ∧
      Fintype.card V ≤ 2*A.card + 2*(t + 36*R + 36*R*q) ∧
      ∀ a ∈ A, (A.filter (G.adj a)).card ≤ Fintype.card V / q := by
  classical
  let A₀ := neighbours G x \ neighbours G y
  let s := Fintype.card V / q
  let D := A₀.filter (fun a => s < (A₀.filter (G.adj a)).card)
  let A := A₀ \ D
  have hD : D.card * (s+1) ≤ 36*R*Fintype.card V :=
    (card_large_weights A₀ (fun a => (A₀.filter (G.adj a)).card) s).trans
      ((internal_degrees_le_incidence G x A₀ Finset.sdiff_subset).trans htri)
  have hDc : D.card ≤ 36*R*q := by
    apply Nat.le_of_mul_le_mul_right (c := s+1) _ (Nat.zero_lt_succ s)
    have h := Nat.mul_le_mul_left (36*R) (Nat.lt_mul_div_succ (Fintype.card V) hq).le
    change 36*R*Fintype.card V ≤ 36*R*(q*(s+1)) at h
    exact hD.trans (by simpa only [Nat.mul_assoc] using h)
  have hAc : A.card + D.card = A₀.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hn : A₀.card + (commonNeighbours G x y).card = (neighbours G x).card :=
    Finset.card_sdiff_add_card_inter _ _
  have hd : G.colourDegree x ≤ (neighbours G x).card := Finset.card_image_le
  refine ⟨A, Finset.sdiff_subset, by omega, ?_⟩
  intro a ha
  have ha' := Finset.mem_sdiff.mp ha
  have hsmall : (A₀.filter (G.adj a)).card ≤ s := by
    by_contra hn
    exact ha'.2 (Finset.mem_filter.mpr ⟨ha'.1, by omega⟩)
  exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans hsmall

/-- Large disjoint parts with small internal degrees inherit almost all
    colours across the partition. All error terms are explicit integers. -/
theorem cross_palette_from_internal (A B : Finset V) (e s t : ℕ)
    (hdis : Disjoint A B)
    (hA : Fintype.card V ≤ 2*A.card + 2*e)
    (a : V) (hmin : Fintype.card V ≤ 2*G.colourDegree a + 2*t)
    (hint : (A.filter (G.adj a)).card ≤ s) :
    B.card ≤ (G.paletteTo a B).card + (t + e + s) := by
  classical
  let O := Finset.univ \ (A ∪ B)
  have hO : O.card + (A.card + B.card) = Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    rwa [Finset.card_univ, Finset.card_union_of_disjoint hdis] at h
  have hc : G.colourDegree a ≤ (G.paletteTo a B).card +
      ((A.filter (G.adj a)) ∪ O).card := by
    apply colourDegree_le_palette_add_cover
    intro y hadj
    by_cases hyB : y ∈ B
    · exact Or.inl hyB
    right
    by_cases hyA : y ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyA,hadj⟩)
    · exact Finset.mem_union_right _ (by simp [O, hyA, hyB])
  have hcard := Finset.card_union_le (A.filter (G.adj a)) O
  omega

/-- A concrete (deliberately nonoptimal) threshold for error at most `m/q`. -/
def stabilityThreshold (t q : ℕ) : ℕ :=
  (40*t+4) * (144*q*(4*q+1))^2 + 8*q*t + 1

/-- Uniform finite triangle stability for colour-reduced graphs. The size
    errors and every cross-colour-degree error are at most `m/q`. -/
theorem triangle_stability_reduced (t q : ℕ) (hq : 0 < q)
    (hr : ColourReduced G) (hfree : ¬ Nonempty (RainbowCycle G 3))
    (hmin : ∀ x, Fintype.card V ≤ 2 * G.colourDegree x + 2*t)
    (hlarge : stabilityThreshold t q ≤ Fintype.card V) :
    ∃ A B : Finset V, Disjoint A B ∧
      Fintype.card V ≤ 2*A.card + 2*(Fintype.card V/q) ∧
      Fintype.card V ≤ 2*B.card + 2*(Fintype.card V/q) ∧
      (∀ a ∈ A, B.card ≤ (G.paletteTo a B).card + Fintype.card V/q) ∧
      (∀ b ∈ B, A.card ≤ (G.paletteTo b A).card + Fintype.card V/q) := by
  classical
  let n := Fintype.card V
  let q₀ := 4*q
  let Q := 144*q*(4*q+1)
  have hnpos : 0 < n := by dsimp [stabilityThreshold] at hlarge; omega
  have hn8 : 8*q*t ≤ n := by dsimp [stabilityThreshold] at hlarge; omega
  have hn4 : 4*t ≤ n := by nlinarith
  have hdense := dense_directedEdges G t hmin hn4
  have hE : (directedEdges G).Nonempty := Finset.card_pos.mp (by
    change n^2 ≤ _ at hdense
    nlinarith)
  obtain ⟨⟨u,w⟩, huw⟩ := hE
  obtain ⟨v,c,hu,hm⟩ := exists_max_mono G (Finset.mem_filter.mp huw).2
  let R := (monoNeighbours G v c).card
  have hRsmall : Q*R ≤ n := max_mono_uniform G hr hfree hu hm t Q hmin (by
    dsimp [stabilityThreshold,Q] at hlarge ⊢; omega)
  have htri := triangleTriples_card_le G hfree R hm
  obtain ⟨x,y,_,hxtri,hytri,hcommon⟩ := exists_low_triangle_edge G t R hmin hn4 hnpos htri
  have hq₀ : 0 < q₀ := by dsimp [q₀]; omega
  obtain ⟨A,hA,hAs,hAi⟩ := prune_neighbourhood G x y t R q₀ hq₀ (hmin x) hxtri hcommon
  obtain ⟨B,hB,hBs,hBi⟩ := prune_neighbourhood G y x t R q₀ hq₀ (hmin y) hytri
    (by simpa only [commonNeighbours, Finset.inter_comm] using hcommon)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzB
    exact (Finset.mem_sdiff.mp (hA hzA)).2 (Finset.mem_sdiff.mp (hB hzB)).1
  let e := t + 36*R + 36*R*q₀
  have herr : t + e + n/q₀ ≤ n/q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    have hs := Nat.div_mul_le_self n q₀
    have hR' : 4*q*(36*R + 36*R*q₀) ≤ n := by
      dsimp [Q,q₀] at hRsmall ⊢
      nlinarith only [hRsmall]
    dsimp [e,q₀] at hs hR' ⊢
    nlinarith only [hn8, hR', hs]
  have he : e ≤ n/q := (Nat.le_add_left e t).trans
    ((Nat.le_add_right (t+e) (n/q₀)).trans herr)
  refine ⟨A,B,hdis, hAs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 he) _),
    hBs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 he) _), ?_, ?_⟩
  · intro a ha
    exact (cross_palette_from_internal G A B e (n/q₀) t hdis hAs a (hmin a) (hAi a ha)).trans
      (Nat.add_le_add_left herr _)
  · intro b hb
    exact (cross_palette_from_internal G B A e (n/q₀) t hdis.symm hBs b (hmin b) (hBi b hb)).trans
      (Nat.add_le_add_left herr _)

/-- The full finite uniform version of manuscript triangle-stability.
    Edge minimality is unnecessary in this statement: a palette-preserving
    reduced spanning subgraph is constructed in the proof. -/
theorem triangle_stability (t q : ℕ) (hq : 0 < q)
    (hfree : ¬ Nonempty (RainbowCycle G 3))
    (hmin : ∀ x, Fintype.card V ≤ 2 * G.colourDegree x + 2*t)
    (hlarge : stabilityThreshold t q ≤ Fintype.card V) :
    ∃ A B : Finset V, Disjoint A B ∧
      Fintype.card V ≤ 2*A.card + 2*(Fintype.card V/q) ∧
      Fintype.card V ≤ 2*B.card + 2*(Fintype.card V/q) ∧
      (∀ a ∈ A, B.card ≤ (G.paletteTo a B).card + Fintype.card V/q) ∧
      (∀ b ∈ B, A.card ≤ (G.paletteTo b A).card + Fintype.card V/q) := by
  classical
  obtain ⟨F,hc,hs,hp,hr⟩ := exists_colourReduced G
  have hfreeF : ¬ Nonempty (RainbowCycle F 3) := by
    rintro ⟨R⟩
    apply hfree
    exact ⟨{R with
      adjacent := fun i => hs _ _ (R.adjacent i)
      colours_injective := by simpa only [hc] using R.colours_injective}⟩
  have hminF (x : V) : Fintype.card V ≤ 2*F.colourDegree x+2*t := by
    simpa only [ColouredGraph.colourDegree, hp] using hmin x
  obtain ⟨A,B,hd,hA,hB,hAB,hBA⟩ := triangle_stability_reduced F t q hq hr hfreeF hminF hlarge
  have hpal (x : V) (W : Finset V) : (F.paletteTo x W).card ≤ (G.paletteTo x W).card := by
    apply Finset.card_le_card
    intro c hcF
    obtain ⟨y,hy,ha,he⟩ := (F.mem_paletteTo _ _ _).mp hcF
    exact (G.mem_paletteTo _ _ _).mpr ⟨y,hy,hs _ _ ha,by simpa only [hc] using he⟩
  exact ⟨A,B,hd,hA,hB,
    fun a ha => (hAB a ha).trans (Nat.add_le_add_right (hpal a B) _),
    fun b hb => (hBA b hb).trans (Nat.add_le_add_right (hpal b A) _)⟩

end TriangleProof
end PrescribedRainbowCycles
