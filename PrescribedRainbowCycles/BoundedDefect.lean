module

public import PrescribedRainbowCycles.SeedPaths
/-! PALOMAR MODULE ROLE: Bounded-defect bridge for prescribed odd cycles. -/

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










/-- Path separation for a rainbow spoke family together with one exceptional
    monochromatic spoke class. -/
theorem sigma_endpoints_mono_union (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (hfree : ¬ Nonempty (RainbowCycle G ℓ)) (z : V) (c : C) (X : Finset V)
    (hX : ∀ x∈X, G.adj z x ∧ G.colour z x ≠ c)
    (hXi : Set.InjOn (G.colour z) X) :
    ∀ y∈endpoints G z (ℓ-2) ∅ {c},
      (sigmaColours G z (X ∪ monoNeighbours G z c) y).card ≤ 3*ℓ := by
  intro y hy
  obtain ⟨P,hPz,hPy,_,hPC⟩ := (Finset.mem_filter.mp hy).2
  have hcP : c ∉ pathColours P := fun h =>
    Finset.disjoint_left.mp hPC h (Finset.mem_singleton_self _)
  have h := path_separation P (by omega) (X ∪ monoNeighbours G z c) (by
    rw [hPz]
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hX x hx).1
    · exact (Finset.mem_filter.mp hx).2.1) (by
    rw [hPz]
    intro x hx w hw he hc
    have hxX : x∈X := by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hx
      · exact False.elim (hcP ((Finset.mem_filter.mp hx).2.2 ▸ hc))
    have hwX : w∈X := by
      rcases Finset.mem_union.mp hw with hw | hw
      · exact hw
      · exact False.elim (hcP (he.trans (Finset.mem_filter.mp hw).2.2 ▸ hc))
    exact hXi hxX hwX he) (by simpa only [show ℓ-2+2=ℓ by omega] using hfree)
  simpa only [hPz,hPy,show ℓ-2+2=ℓ by omega] using h


/-- A concrete two-edge rainbow seed. -/
def twoEdgePath (z u x : V) (hzu : G.adj z u) (hux : G.adj u x)
    (hzx : z ≠ x) (hc : G.colour z u ≠ G.colour u x) : RainbowPath G 2 where
  vertex := ![z,u,x]
  injective := by
    have hne₁ : z≠u := fun he => G.adj_irrefl u (he ▸ hzu)
    have hne₂ : u≠x := fun he => G.adj_irrefl x (he ▸ hux)
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  adjacent := by
    intro i
    fin_cases i
    · exact hzu
    · exact hux
  colours_injective := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all


/-- Maximum monochromatic degree in a near-half-degree colour-reduced graph
    with no prescribed odd cycle. This is the first half of the bridge proof. -/
theorem max_mono_bounded_defect (ℓ d t : ℕ) (hℓ : 5 ≤ ℓ) (hodd : Odd ℓ)
    (hr : ColourReduced G) (hfree : ¬ Nonempty (RainbowCycle G ℓ))
    (hd : G.MinimumColourDegreeAtLeast d) (horder : Fintype.card V ≤ 2*d+2*t+1)
    (hd₁ : 36*ℓ+1 ≤ d) (hd₂ : 32*(ℓ+2*t+3) ≤ d)
    (z : V) (c : C) (hU : (monoNeighbours G z c).Nonempty)
    (hm : ∀ x a, (monoNeighbours G x a).card ≤ (monoNeighbours G z c).card) :
    (monoNeighbours G z c).card ≤ 12*ℓ+8*t+5 := by
  classical
  by_contra hRlarge
  let U := monoNeighbours G z c
  let R := U.card
  have hR : 1 < R := by change ¬R ≤ _ at hRlarge; omega
  obtain ⟨X₀,hX₀,hXi₀,hXc₀⟩ := exists_other_colour_reps G hU
  obtain ⟨X,hsub,hXcard⟩ := Finset.exists_subset_card_eq (show d-1 ≤ X₀.card by
    have hv := hd z; omega)
  have hXc : X.card+1=d := by omega
  have hX : ∀ x∈X, G.adj z x ∧ G.colour z x≠c := fun x hx => hX₀ x (hsub hx)
  have hXi : Set.InjOn (G.colour z) X := hXi₀.mono hsub
  have hdis : Disjoint X U := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    exact (hX x hx).2 (Finset.mem_filter.mp hu).2.2
  have hvX : z∉X := fun hx => G.adj_irrefl z (hX z hx).1
  have hinternal : ∀ x∈X, ∀ y∈X, G.adj x y → G.colour x y=c := by
    intro x hx y hy hxy
    by_contra hcol
    let Z := endpoints G z (ℓ-2) ∅ {c}
    have hZX := triangle_path G ℓ d hℓ hfree hd z x y {c} (hX x hx).1 hxy (hX y hy).1
      (by rintro ⟨he,_⟩; exact G.adj_irrefl y (hXi hx hy he ▸ hxy))
      (by simpa using (hX x hx).2) (by simpa using (hX y hy).2) (by simpa using hcol)
    change 3*d ≤ 2*Z.card+3*(({c} : Finset C).card+4*ℓ) at hZX
    rw [Finset.card_singleton] at hZX
    have hZpos : 0 < Z.card := by omega
    have hZsize : 4*X.card ≤ 3*Z.card := by omega
    have hzZ : z∉Z := by
      intro hz
      obtain ⟨P,hPz,hPz',_,_⟩ := (Finset.mem_filter.mp hz).2
      have hi := congrArg Fin.val (P.injective (hPz'.trans hPz.symm))
      simp only [Fin.val_last,Fin.val_zero] at hi
      omega
    have hT : ∀ x∈X∪U, G.adj z x := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact (hX a ha).1
      · exact (Finset.mem_filter.mp ha).2.1
    have havg := average_sigma G hr z (X∪U) Z hT hzZ d R (fun y _ => hd y) hm
    have hsig := Finset.sum_le_sum (sigma_endpoints_mono_union G ℓ (by omega) hfree z c X hX hXi)
    change (∑ y∈Z, (sigmaColours G z (X∪U) y).card) ≤ ∑ _y∈Z, 3*ℓ at hsig
    simp only [Finset.sum_const,smul_eq_mul] at hsig
    have huniq := uniqueSpokes_mono_union G z c X
    change (R-1)*(uniqueSpokes G z (X∪U)).card ≤ (R-1)*X.card at huniq
    rw [Finset.card_union_of_disjoint hdis] at havg
    have horderZ := Nat.mul_le_mul_right Z.card horder
    have hsizeR := Nat.mul_le_mul_left (R-1) hZsize
    have hRsub : R-1+1=R := by omega
    have hineq : (R-1)*Z.card ≤ (12*ℓ+8*t+4)*Z.card := by nlinarith
    have hfinal := Nat.le_of_mul_le_mul_right hineq hZpos
    change ¬ R ≤ _ at hRlarge
    omega
  let Y := Finset.univ \ insert z X
  have hYc : Y.card+d=Fintype.card V := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert z X))
    rw [Finset.card_univ,Finset.card_insert_of_notMem hvX] at h
    change Y.card+(X.card+1)=Fintype.card V at h
    omega
  have hSetting : SeedSetting G z X Y c d (2*t+1) := {
    cover := by
      intro a
      by_cases ha : a∈insert z X
      · rcases Finset.mem_insert.mp ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩))
    z_not_y := by simp [Y]
    disjoint_xy := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem ha)
    card_x := hXc
    card_y := by omega
    minimum := hd
    spokes := hX
    injective := hXi
    internal := hinternal }
  have hnoseed : ∀ u x, G.adj z u → G.adj u x → x∈X →
      G.colour z u=G.colour u x := by
    intro u x hzu hux hx
    by_contra hc
    apply hfree
    exact hSetting.rainbow_cycle ℓ hℓ hodd (by omega)
      (twoEdgePath G z u x hzu hux (fun he => G.adj_irrefl x (he ▸ (hX x hx).1)) hc)
      rfl hx
  have hXind : ∀ x∈X, ∀ y∈X, ¬G.adj x y := by
    intro x hx y hy hxy
    exact (hX x hx).2 ((hnoseed x y (hX x hx).1 hxy hy).trans (hinternal x hx y hy hxy))
  have hUX : ∀ u∈U, ∀ x∈X, G.adj x u → G.colour x u=c := by
    intro u hu x hx hxu
    obtain ⟨_,hzu,hc⟩ := Finset.mem_filter.mp hu
    exact (G.colour_symm hxu).trans ((hnoseed u x hzu (G.adj_symm hxu) hx).symm.trans hc)
  have hUY : U⊆Y := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    rintro h
    rcases Finset.mem_insert.mp h with rfl | hx
    · exact G.adj_irrefl _ (Finset.mem_filter.mp hu).2.1
    · exact Finset.disjoint_left.mp hdis hx hu
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<X.card by omega)
  obtain ⟨S,hS,_,_,hSc⟩ := representatives_avoiding G x (Y\U) {G.colour z x,c} (by
    intro y ha hy
    rcases hSetting.cover y with rfl | hyX | hyY
    · simp [G.colour_symm ha]
    · exact False.elim (hXind x hx y hyX ha)
    · have hyU : y∈U := by simpa only [Finset.mem_sdiff,hyY,true_and,not_not] using hy
      simp [hUX y hyU x hx ha])
  have hScard := Finset.card_le_card hS
  have hpair : ({G.colour z x,c} : Finset C).card ≤ 2 := by
    simpa using Finset.card_insert_le (G.colour z x) ({c} : Finset C)
  have hsplit := Finset.card_sdiff_add_card_eq_card hUY
  have hxD := hd x
  change ¬R ≤ _ at hRlarge
  change (Y\U).card+R=Y.card at hsplit
  omega


/-- Restore the original edges on a finite vertex set to a colour-preserving
    spanning subgraph. -/
def restoreInduced (F : ColouredGraph V C) (hc : F.colour=G.colour) (T : Finset V) :
    ColouredGraph V C where
  adj x y := F.adj x y ∨ (G.adj x y ∧ x∈T ∧ y∈T)
  adj_symm := by
    intro x y h
    rcases h with h | ⟨h,hx,hy⟩
    · exact Or.inl (F.adj_symm h)
    · exact Or.inr ⟨G.adj_symm h,hy,hx⟩
  adj_irrefl := by intro x h; rcases h with h | h; exact F.adj_irrefl x h; exact G.adj_irrefl x h.1
  colour := G.colour
  colour_symm := by
    intro x y h
    rcases h with h | h
    · simpa only [hc] using F.colour_symm h
    · exact G.colour_symm h.1

/-- Restoring a finite induced set adds at most its size to each
    monochromatic degree and never decreases colour-degree. -/
theorem restoreInduced_bounds (F : ColouredGraph V C) (hc : F.colour=G.colour)
    (T : Finset V) (x : V) (c : C) :
    F.colourDegree x ≤ (restoreInduced G F hc T).colourDegree x ∧
    (monoNeighbours (restoreInduced G F hc T) x c).card ≤ (monoNeighbours F x c).card+T.card := by
  constructor
  · apply Finset.card_le_card
    intro a ha
    obtain ⟨y,hy,hxy,hcol⟩ := (F.mem_paletteTo _ _ _).mp ha
    exact ((restoreInduced G F hc T).mem_paletteTo _ _ _).mpr
      ⟨y,hy,Or.inl hxy,by simpa only [restoreInduced,hc] using hcol⟩
  · apply le_trans (Finset.card_le_card (show monoNeighbours (restoreInduced G F hc T) x c ⊆
        monoNeighbours F x c ∪ T from ?_)) (Finset.card_union_le _ _)
    intro y hy
    obtain ⟨_,hxy,hcol⟩ := Finset.mem_filter.mp hy
    rcases hxy with ha | ha
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,ha,by simpa only [restoreInduced,hc] using hcol⟩)
    · exact Finset.mem_union_right _ ha.2.2


/-- Incoming separating arcs are bounded by separating colours times the
    maximum monochromatic degree. -/
theorem separating_arcs_in (z y : V) (S : Finset V) (R : ℕ)
    (hm : ∀ x c, (monoNeighbours G x c).card ≤ R) :
    (S.filter (fun x => G.adj x y ∧ G.colour x y≠G.colour z x)).card ≤
      (sigmaColours G z S y).card*R := by
  classical
  let A := S.filter (fun x => G.adj x y ∧ G.colour x y≠G.colour z x)
  have hc := Finset.card_eq_sum_card_image (fun x => G.colour x y) A
  have hb : ∀ c∈A.image (fun x => G.colour x y),
      (A.filter (fun x => G.colour x y=c)).card ≤ R := by
    intro c _
    apply le_trans _ (hm y c)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA,hcol⟩ := Finset.mem_filter.mp hx
    have hxy := (Finset.mem_filter.mp hxA).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,G.adj_symm hxy,
      (G.colour_symm (G.adj_symm hxy)).trans hcol⟩
  have hsum := Finset.sum_le_sum hb
  rw [← hc] at hsum
  simpa only [Finset.sum_const,smul_eq_mul,sigmaColours,A] using hsum


/-- The final directed-arc count, stated with an arbitrary low-indegree set. -/
theorem separating_arcs_count (z : V) (S Z : Finset V) (d a : ℕ)
    (hS : S.card=d) (hd : G.MinimumColourDegreeAtLeast d)
    (hZ : ∀ y∈Z,
      (S.filter (fun x => G.adj x y ∧ G.colour x y≠G.colour z x)).card ≤ a) :
    d*d ≤ (Finset.univ\Z).card*d+a*Z.card+d := by
  classical
  let r := fun x y => G.adj x y ∧ G.colour x y≠G.colour z x
  have hrow : ∀ x∈S, d ≤ (Finset.univ.filter (r x)).card+1 := by
    intro x _
    have h := G.colour_degree_after_vertices_and_colours x ∅ {G.colour z x}
    simp only [Finset.card_empty,Finset.card_singleton,Finset.sdiff_empty,Nat.add_zero] at h
    have hp : G.paletteTo x Finset.univ \ {G.colour z x} ⊆
        (Finset.univ.filter (r x)).image (G.colour x) := by
      intro c hc
      obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hc
      obtain ⟨y,_,ha,he⟩ := (G.mem_paletteTo _ _ _).mp hp
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,
        by intro he'; apply hn; simp [← he,he']⟩,he⟩
    have hpc := (Finset.card_le_card hp).trans Finset.card_image_le
    have hdx := hd x
    omega
  have hrows := Finset.sum_le_sum hrow
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,hS,Nat.mul_one] at hrows
  have he : (∑ x∈S, (Finset.univ.filter (r x)).card) =
      ∑ y : V, (S.filter (fun x => r x y)).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  rw [he] at hrows
  have hcols : ∀ y : V, (S.filter (fun x => r x y)).card ≤ if y∈Z then a else d := by
    intro y
    by_cases hy : y∈Z
    · rw [ite_eq_left hy]
      exact hZ y hy
    · rw [ite_eq_right hy,←hS]
      exact Finset.card_le_card (Finset.filter_subset _ _)
  have hcs := Finset.sum_le_sum (fun y (_ : y∈Finset.univ) => hcols y)
  have hsplit : (∑ y : V, if y∈Z then a else d) = Z.card*a+(Finset.univ\Z).card*d := by
    have hn : Finset.univ.filter (fun y : V => y∉Z) = Finset.univ\Z := by
      ext y
      simp
    rw [Finset.sum_ite]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,hn,Finset.sum_const,smul_eq_mul]
  rw [hsplit] at hcs
  nlinarith


omit [Fintype V] [DecidableEq V] [DecidableEq C] in
/-- Read a three-cycle as a concrete rainbow triangle in cyclic order. -/
theorem rainbowTriangle_data (T : RainbowCycle G 3) :
    IsRainbowTriangle G (T.vertex 0) (T.vertex 1) (T.vertex 2) := by
  refine ⟨T.adjacent 0,T.adjacent 1,T.adjacent 2,?_,?_,?_⟩
  · intro he
    have hi : (0 : Fin 3)=1 := T.colours_injective he
    exact (by decide : (0 : Fin 3)≠1) hi
  · intro he
    have hi : (1 : Fin 3)=2 := T.colours_injective he
    exact (by decide : (1 : Fin 3)≠2) hi
  · intro he
    have hi : (0 : Fin 3)=2 := T.colours_injective he
    exact (by decide : (0 : Fin 3)≠2) hi


/-- The last arc-counting step of the bridge. Bounded monochromatic degree
    and a rainbow triangle force the prescribed cycle. -/
theorem rainbow_cycle_of_bounded_mono (ℓ d t R : ℕ) (hℓ : 5 ≤ ℓ)
    (hd : G.MinimumColourDegreeAtLeast d) (horder : Fintype.card V ≤ 2*d+2*t+1)
    (hm : ∀ x c, (monoNeighbours G x c).card ≤ R)
    (hcoef : 18*ℓ*R ≤ d) (hlarge : 20*ℓ+8*t+8 < d)
    (T : RainbowCycle G 3) : Nonempty (RainbowCycle G ℓ) := by
  classical
  by_contra hfree
  let v := T.vertex 0
  let x := T.vertex 1
  let y := T.vertex 2
  have hT := rainbowTriangle_data G T
  have hvy : G.adj v y := G.adj_symm hT.2.2.1
  obtain ⟨S₀,_,hSa₀,hSi₀,hSc₀⟩ := exists_palette_representatives G v Finset.univ
  obtain ⟨S,hSsub,hSc⟩ := Finset.exists_subset_card_eq (show d ≤ S₀.card by
    rw [hSc₀]; exact hd v)
  have hSa : ∀ a∈S, G.adj v a := fun a ha => hSa₀ a (hSsub ha)
  have hSi : Set.InjOn (G.colour v) S := hSi₀.mono hSsub
  let Z := endpoints G v (ℓ-2) ∅ ∅
  have hZsize := triangle_path G ℓ d hℓ hfree hd v x y ∅ hT.1 hT.2.1 hvy (by
    rintro ⟨he,_⟩
    exact hT.2.2.2.2.2 (he.trans (G.colour_symm hvy))) (by simp) (by simp) (by simp)
  simp only [Finset.card_empty,Nat.zero_add] at hZsize
  change 3*d ≤ 2*Z.card+3*(4*ℓ) at hZsize
  have hsig : ∀ a∈Z, (sigmaColours G v S a).card ≤ 3*ℓ := by
    intro a ha
    obtain ⟨P,hPv,hPa,_,_⟩ := (Finset.mem_filter.mp ha).2
    have hh := path_separation P (by omega) S (by simpa only [hPv] using hSa)
      (by rw [hPv]; intro b hb c hc he _; exact hSi hb hc he)
      (by simpa only [show ℓ-2+2=ℓ by omega] using hfree)
    simpa only [hPv,hPa,show ℓ-2+2=ℓ by omega] using hh
  have harcs := separating_arcs_count G v S Z d (3*ℓ*R) hSc hd (by
    intro a ha
    exact (separating_arcs_in G v a S R hm).trans (Nat.mul_le_mul_right R (hsig a ha)))
  have hcomp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
  rw [Finset.card_univ] at hcomp
  have hcoefZ := Nat.mul_le_mul_right Z.card hcoef
  have horderD := Nat.mul_le_mul_right d hcomp.le
  have horderD' := Nat.mul_le_mul_right d hcomp.ge
  have hineq : (6*d+5*Z.card)*d ≤ (6*Fintype.card V+6)*d := by nlinarith
  have hfinal := Nat.le_of_mul_le_mul_right hineq (by omega : 0<d)
  omega


/-- A deliberately unoptimized explicit degree threshold for the bridge. -/
def bridgeDegreeThreshold (ℓ t : ℕ) : ℕ :=
  36*ℓ+1 + 32*(ℓ+2*t+3) + 18*ℓ*(12*ℓ+8*t+8) + 20*ℓ+8*t+9

/-- The bounded-defect bridge with an explicit finite threshold. -/
theorem bounded_defect_bridge (ℓ t : ℕ) (hℓ : 5 ≤ ℓ) (hodd : Odd ℓ)
    (hn : 2*(bridgeDegreeThreshold ℓ t+t) ≤ Fintype.card V)
    (hd : G.MinimumColourDegreeAtLeast (Fintype.card V/2-t))
    (htriangle : Nonempty (RainbowCycle G 3)) : Nonempty (RainbowCycle G ℓ) := by
  classical
  by_contra hfree
  obtain ⟨T⟩ := htriangle
  let d := Fintype.card V/2-t
  let R := 12*ℓ+8*t+5
  have hdlarge : bridgeDegreeThreshold ℓ t ≤ d := by omega
  have horder : Fintype.card V ≤ 2*d+2*t+1 := by omega
  have hd₁ : 36*ℓ+1 ≤ d := by dsimp [bridgeDegreeThreshold] at hdlarge; omega
  have hd₂ : 32*(ℓ+2*t+3) ≤ d := by dsimp [bridgeDegreeThreshold] at hdlarge; omega
  have hd₃ : 18*ℓ*(R+3) ≤ d := by
    have he : R+3=12*ℓ+8*t+8 := by dsimp [R]
    rw [he]
    dsimp [bridgeDegreeThreshold] at hdlarge
    omega
  have hd₄ : 20*ℓ+8*t+8 < d := by dsimp [bridgeDegreeThreshold] at hdlarge; omega
  obtain ⟨F,hc,hs,hp,hr⟩ := exists_colourReduced G
  have hdF : F.MinimumColourDegreeAtLeast d := by
    intro x
    change d ≤ (F.paletteTo x Finset.univ).card
    rw [hp x]
    exact hd x
  have hfreeF : ¬ Nonempty (RainbowCycle F ℓ) := by
    rintro ⟨C⟩
    apply hfree
    exact ⟨{ C with adjacent := fun i => hs _ _ (C.adjacent i)
                    colours_injective := by simpa only [hc] using C.colours_injective }⟩
  have hpos : 0 < (F.paletteTo (T.vertex 0) Finset.univ).card := by
    have hh := hdF (T.vertex 0)
    change d ≤ (F.paletteTo (T.vertex 0) Finset.univ).card at hh
    omega
  obtain ⟨c,hcp⟩ := Finset.card_pos.mp hpos
  obtain ⟨b,_,hab,_⟩ := (F.mem_paletteTo _ _ _).mp hcp
  obtain ⟨z,c,hU,hm⟩ := exists_max_mono F hab
  have hRbound := max_mono_bounded_defect F ℓ d t hℓ hodd hr hfreeF hdF horder hd₁ hd₂ z c hU hm
  have hmF : ∀ x a, (monoNeighbours F x a).card ≤ R :=
    fun x a => (hm x a).trans hRbound
  let H := restoreInduced G F hc T.vertices
  have hsH : ∀ x y, H.adj x y → G.adj x y := by
    intro x y ha
    rcases ha with ha | ha
    · exact hs x y ha
    · exact ha.1
  have hdH : H.MinimumColourDegreeAtLeast d := fun x =>
    (hdF x).trans (restoreInduced_bounds G F hc T.vertices x c).1
  have hmH : ∀ x a, (monoNeighbours H x a).card ≤ R+3 := by
    intro x a
    have hh := (restoreInduced_bounds G F hc T.vertices x a).2
    rw [T.card_vertices] at hh
    exact hh.trans (Nat.add_le_add_right (hmF x a) 3)
  let TH : RainbowCycle H 3 := {
    T with
    adjacent := by
      intro i
      exact Or.inr ⟨T.adjacent i,
        Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
        Finset.mem_image.mpr ⟨finRotate 3 i,Finset.mem_univ _,rfl⟩⟩ }
  obtain ⟨C⟩ := rainbow_cycle_of_bounded_mono H ℓ d t (R+3) hℓ hdH horder hmH hd₃ hd₄ TH
  apply hfree
  exact ⟨{ C with adjacent := fun i => hsH _ _ (C.adjacent i) }⟩

end BridgeProof

/-- The original bounded-defect target, with all original quantifiers intact. -/
theorem boundedDefectBridgeGoal : Unformalized.BoundedDefectBridgeGoal.{u,v} := by
  intro ℓ hℓ hodd t
  refine ⟨2*(BridgeProof.bridgeDegreeThreshold ℓ t+t),?_⟩
  intro V C _ _ _ G hn hd htriangle
  exact BridgeProof.bounded_defect_bridge G ℓ t hℓ hodd hn hd htriangle

end PrescribedRainbowCycles
