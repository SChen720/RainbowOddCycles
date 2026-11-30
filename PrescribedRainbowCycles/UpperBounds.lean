module

public import PrescribedRainbowCycles.BoundedDefect
/-! PALOMAR MODULE ROLE: Globally rainbow upper bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.propDecidable
universe u v

namespace PrescribedRainbowCycles
namespace UpperProof

open TriangleProof
open scoped BigOperators
variable {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [DecidableEq C]
variable (G : ColouredGraph V C)










open BridgeProof
variable {G} {k : ℕ}

/-- A cycle together with its length, used only while replacing components. -/
abbrev CyclePacket (G : ColouredGraph V C) := Σ n : ℕ, RainbowCycle G n

/-- Cast only the length index; the actual vertices and colours are unchanged. -/
def packetCycle (P : CyclePacket G) {n : ℕ} (h : P.1=n) : RainbowCycle G n := h ▸ P.2

omit [Fintype V] in
/-- Length casts preserve the concrete cycle data. -/
theorem packetCycle_sets (P : CyclePacket G) {n : ℕ} (h : P.1=n) :
    (packetCycle P h).vertices=P.2.vertices ∧ (packetCycle P h).colours=P.2.colours := by
  rcases P with ⟨n,P⟩
  cases h
  exact ⟨rfl,rfl⟩

/-- Validity during replacement: vertex disjointness always, and colour
    disjointness precisely when globally rainbow packing is requested. -/
def FamilyValid (keep : Bool) (F : Fin k → CyclePacket G) : Prop :=
  (∀ i j, i≠j → Disjoint (F i).2.vertices (F j).2.vertices) ∧
  (keep=true → ∀ i j, i≠j → Disjoint (F i).2.colours (F j).2.colours)

omit [Fintype V] in
/-- Replacing one member by a disjoint cycle preserves the whole family. -/
theorem family_update (keep : Bool) (F : Fin k → CyclePacket G) (q : Fin k)
    (R : CyclePacket G) (hF : FamilyValid keep F)
    (hv : ∀ i, i≠q → Disjoint R.2.vertices (F i).2.vertices)
    (hc : keep=true → ∀ i, i≠q → Disjoint R.2.colours (F i).2.colours) :
    FamilyValid keep (Function.update F q R) := by
  classical
  dsimp only [FamilyValid]
  constructor
  · intro i j hij
    by_cases hi : i=q
    · subst i
      rw [Function.update_self,Function.update_of_ne (Ne.symm hij)]
      exact hv j (Ne.symm hij)
    by_cases hj : j=q
    · subst j
      rw [Function.update_self,Function.update_of_ne hi]
      exact (hv i hi).symm
    rw [Function.update_of_ne hi,Function.update_of_ne hj]
    exact hF.1 i j hij
  · intro hg i j hij
    by_cases hi : i=q
    · subst i
      rw [Function.update_self,Function.update_of_ne (Ne.symm hij)]
      exact hc hg j (Ne.symm hij)
    by_cases hj : j=q
    · subst j
      rw [Function.update_self,Function.update_of_ne hi]
      exact (hc hg i hi).symm
    rw [Function.update_of_ne hi,Function.update_of_ne hj]
    exact hF.2 hg i j hij

omit [Fintype V] in
/-- Union sizes are controlled by the sum of the prescribed upper lengths. -/
theorem family_union_card (F : Fin k → CyclePacket G) (lengths : Fin k → ℕ)
    (hL : ∀ i, (F i).1 ≤ lengths i) (I : Finset (Fin k)) :
    (I.biUnion (fun i => (F i).2.vertices)).card ≤ ∑ i, lengths i ∧
    (I.biUnion (fun i => (F i).2.colours)).card ≤ ∑ i, lengths i := by
  constructor
  · apply Finset.card_biUnion_le.trans
    apply le_trans (Finset.sum_le_sum (fun i _ => (F i).2.card_vertices.le.trans (hL i)))
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  · apply Finset.card_biUnion_le.trans
    apply le_trans (Finset.sum_le_sum (fun i _ => (F i).2.card_colours.le.trans (hL i)))
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ I)


/-- Replace one triangle by its prescribed odd cycle, deleting all other
    components and, in the global case, their colours before using the bridge. -/
theorem replace_triangle (keep : Bool) (F : Fin k → CyclePacket G)
    (lengths : Fin k → ℕ) (q : Fin k)
    (hF : FamilyValid keep F) (hL : ∀ i, (F i).1 ≤ lengths i) (htri : (F q).1=3)
    (hℓ : 5 ≤ lengths q) (hodd : Odd (lengths q))
    (hd : G.MinimumColourDegreeAtLeast (Fintype.card V/2))
    (hn : 2*(bridgeDegreeThreshold (lengths q) (2*∑ i, lengths i)+2*∑ i, lengths i) +
      (∑ i, lengths i) ≤ Fintype.card V) :
    ∃ R : RainbowCycle G (lengths q),
      FamilyValid keep (Function.update F q ⟨lengths q,R⟩) := by
  classical
  let I := Finset.univ.erase q
  let S := I.biUnion (fun i => (F i).2.vertices)
  let A := I.biUnion (fun i => (F i).2.colours)
  let Q : Finset C := if keep=true then A else ∅
  let L := ∑ i, lengths i
  have hcard := family_union_card F lengths hL I
  have hS : S.card ≤ L := hcard.1
  have hQ : Q.card ≤ L := by
    by_cases hk : keep=true
    · simpa only [Q,ite_eq_left hk] using hcard.2
    · simp only [Q,ite_eq_right hk,Finset.card_empty]; exact Nat.zero_le _
  have hV : Disjoint (F q).2.vertices S := by
    apply Finset.disjoint_left.mpr
    intro x hx hxs
    obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hxs
    exact Finset.disjoint_left.mp (hF.1 q i (Ne.symm (Finset.mem_erase.mp hi).1)) hx hxi
  have hC : Disjoint (F q).2.colours Q := by
    by_cases hk : keep=true
    · rw [show Q=A from ite_eq_left hk]
      apply Finset.disjoint_left.mpr
      intro c hc hca
      obtain ⟨i,hi,hci⟩ := Finset.mem_biUnion.mp hca
      exact Finset.disjoint_left.mp (hF.2 hk q i (Ne.symm (Finset.mem_erase.mp hi).1)) hc hci
    · simp [Q,hk]
  let T := packetCycle (F q) htri
  have hTsets := packetCycle_sets (F q) htri
  let H := G.deleteVerticesAndColours S Q
  have hN := card_after_deletion S
  have hdH : H.MinimumColourDegreeAtLeast (Fintype.card {x : V // x∉S}/2-2*L) := by
    have hdel := G.minimumColourDegree_after_deletion S Q (Fintype.card V/2) hd
    intro x
    have hx := hdel x
    change Fintype.card V/2-(S.card+Q.card) ≤ H.colourDegree x at hx
    omega
  have hnH : 2*(bridgeDegreeThreshold (lengths q) (2*L)+2*L) ≤
      Fintype.card {x : V // x∉S} := by
    change 2*(bridgeDegreeThreshold (lengths q) (2*L)+2*L)+L ≤ Fintype.card V at hn
    omega
  have hTH : Nonempty (RainbowCycle H 3) := ⟨T.surviveDeletion S Q
    (by simpa only [T,hTsets.1] using hV) (by simpa only [T,hTsets.2] using hC)⟩
  obtain ⟨R⟩ := bounded_defect_bridge H (lengths q) (2*L) hℓ hodd hnH hdH hTH
  let R' := liftDeletedCycle S Q R
  have hR := liftDeletedCycle_avoids S Q R
  refine ⟨R',family_update keep F q ⟨lengths q,R'⟩ hF ?_ ?_⟩
  · intro i hi
    apply hR.1.mono_right
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,hx⟩
  · intro hk i hi
    apply hR.2.mono_right
    rw [show Q=A from ite_eq_left hk]
    intro c hc
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,hc⟩


/-- One finite threshold meeting every length-specific bridge requirement. -/
def assemblyThreshold (lengths : Fin k → ℕ) : ℕ :=
  (∑ i, lengths i) + ∑ i, 2*(bridgeDegreeThreshold (lengths i) (2*∑ j, lengths j)+2*∑ j, lengths j)

/-- Complete finite replacement of an initial triangle packing by prescribed
    odd cycles. The same construction handles both notions of packing. -/
theorem assemble_prescribed_cycles (keep : Bool) (lengths : Fin k → ℕ)
    (hℓ : ∀ i, 3 ≤ lengths i ∧ Odd (lengths i))
    (hd : G.MinimumColourDegreeAtLeast (Fintype.card V/2))
    (hn : assemblyThreshold lengths ≤ Fintype.card V)
    (P₀ : Packing G (fun _ : Fin k => 3)) (hP₀ : keep=true → P₀.globallyRainbow) :
    ∃ P : Packing G lengths, keep=true → P.globallyRainbow := by
  classical
  have hnq (q : Fin k) :
      2*(bridgeDegreeThreshold (lengths q) (2*∑ i, lengths i)+2*∑ i, lengths i)+
        (∑ i, lengths i) ≤ Fintype.card V := by
    have h := Finset.single_le_sum (f := fun i : Fin k =>
      2*(bridgeDegreeThreshold (lengths i) (2*∑ j, lengths j)+2*∑ j, lengths j))
      (fun i (_ : i∈Finset.univ) => Nat.zero_le _) (Finset.mem_univ q)
    dsimp only [assemblyThreshold] at hn
    omega
  have hstage : ∀ r, r≤k → ∃ F : Fin k → CyclePacket G,
      FamilyValid keep F ∧ ∀ i, (F i).1=if i.val<r then lengths i else 3 := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨fun i => ⟨3,P₀.cycles i⟩,⟨P₀.disjoint,hP₀⟩,?_⟩
        intro i
        simp
    | succ r ih =>
        intro hr
        obtain ⟨F,hF,hFi⟩ := ih (by omega)
        let q : Fin k := ⟨r,by omega⟩
        have htri : (F q).1=3 := by rw [hFi]; simp [q]
        have hL : ∀ i, (F i).1 ≤ lengths i := by
          intro i
          rw [hFi]
          split_ifs
          · exact le_rfl
          · exact (hℓ i).1
        have hex : ∃ F' : Fin k → CyclePacket G, FamilyValid keep F' ∧
            ∀ i, (F' i).1=if i=q then lengths q else (F i).1 := by
          by_cases he : lengths q=3
          · refine ⟨F,hF,?_⟩
            intro i
            by_cases hi : i=q
            · subst i
              rw [ite_eq_left rfl,he,htri]
            · rw [ite_eq_right hi]
          · have hlarge : 5 ≤ lengths q := by
              obtain ⟨a,ha⟩ := (hℓ q).2
              have hh := (hℓ q).1
              omega
            obtain ⟨R,hR⟩ := replace_triangle keep F lengths q hF hL htri hlarge (hℓ q).2 hd (hnq q)
            refine ⟨Function.update F q ⟨lengths q,R⟩,hR,?_⟩
            intro i
            by_cases hi : i=q
            · subst i
              rw [Function.update_self,ite_eq_left rfl]
            · rw [Function.update_of_ne hi,ite_eq_right hi]
        obtain ⟨F',hF',hF'i⟩ := hex
        refine ⟨F',hF',?_⟩
        intro i
        rw [hF'i]
        by_cases hi : i=q
        · subst i
          simp [q]
        · rw [ite_eq_right hi,hFi]
          have hne : i.val≠r := fun he => hi (Fin.ext he)
          have he : (i.val<r) = (i.val<r+1) := propext (by omega)
          simp only [he]
  obtain ⟨F,hF,hFi⟩ := hstage k le_rfl
  have hlen : ∀ i, (F i).1=lengths i := by
    intro i
    simpa only [ite_eq_left i.isLt] using hFi i
  let P : Packing G lengths := {
    cycles := fun i => packetCycle (F i) (hlen i)
    disjoint := by
      intro i j hij
      rw [(packetCycle_sets (F i) (hlen i)).1,(packetCycle_sets (F j) (hlen j)).1]
      exact hF.1 i j hij }
  refine ⟨P,?_⟩
  intro hg i j hij
  change Disjoint (packetCycle (F i) (hlen i)).colours (packetCycle (F j) (hlen j)).colours
  rw [(packetCycle_sets (F i) (hlen i)).2,(packetCycle_sets (F j) (hlen j)).2]
  exact hF.2 hg i j hij

end UpperProof

/-- The original globally rainbow prescribed-length upper bound. -/
theorem globalUpperBoundGoal : Unformalized.GlobalUpperBoundGoal.{u,v} := by
  intro k hk lengths hℓ
  refine ⟨UpperProof.assemblyThreshold lengths+TriangleProof.globalTriangleThreshold k,?_⟩
  intro V C _ _ _ G hn hd
  obtain ⟨P,hP⟩ := TriangleProof.global_triangle_packing (G := G) hk (by omega) hd
  have hdhalf : G.MinimumColourDegreeAtLeast (Fintype.card V/2) := by
    intro x
    exact (Nat.le_add_right _ _).trans (hd x)
  obtain ⟨Q,hQ⟩ := UpperProof.assemble_prescribed_cycles true lengths hℓ hdhalf (by omega) P (fun _ => hP)
  exact ⟨Q,hQ rfl⟩

end PrescribedRainbowCycles
