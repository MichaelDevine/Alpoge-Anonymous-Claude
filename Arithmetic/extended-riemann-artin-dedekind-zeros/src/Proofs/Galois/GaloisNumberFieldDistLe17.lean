module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Galois.GaloisNumberFieldNnreal2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_log_le_lem_44 {h : AuxStruct6 L} {aux_sym_9065 : ℝ} {m0 : ℕ} (hL : AuxNs263 h aux_sym_9065 m0) {ι : Type} [Fintype ι]
    (ℓ : ι → h.W.M.F × h.W.M.F) {R B o δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (aux_sym_8683 : ∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B)
    (hpr : ∀ i, aux_sym_2804 (aux_sym_10645 (ℓ i).1) ≤ o ∧ aux_sym_2804 (aux_sym_10645 (ℓ i).2) ≤ o) :
    ∃ (aux_sym_3989 : ι → h.W.M.F × h.W.M.F) (I₀ : Finset aux_sym_247), ∀ i,
      (AuxNs6681 I₀ (aux_sym_3989 i).1 ∧ AuxNs6681 I₀ (aux_sym_3989 i).2) ∧
      (h.IsRat (aux_sym_3989 i).1 (aux_sym_9065 * R) (B + aux_sym_9065 * R * Real.log (2 * R / δ)) ∧
        h.IsRat (aux_sym_3989 i).2 (aux_sym_9065 * R) (B + aux_sym_9065 * R * Real.log (2 * R / δ))) ∧
      (dist (aux_sym_3989 i).1 (ℓ i).1 ≤ aux_sym_9065 * o + δ ∧ dist (aux_sym_3989 i).2 (ℓ i).2 ≤ aux_sym_9065 * o + δ) ∧
      (aux_sym_2804 (aux_sym_10645 (aux_sym_3989 i).1) ≤ δ ∧ aux_sym_2804 (aux_sym_10645 (aux_sym_3989 i).2) ≤ δ) := by
  classical
  have hc : 0 ≤ aux_sym_9065 := by linarith [hL.hundred]
  have hrec : ∀ y : h.W.M.F, h.IsRat y R B → aux_sym_2804 (aux_sym_10645 y) ≤ o →
      ∃ (y' : h.W.M.F) (I : Finset aux_sym_247), AuxNs6681 I y' ∧
        h.IsRat y' (aux_sym_9065 * R) (B + aux_sym_9065 * R * Real.log (2 * R / δ)) ∧
        dist y' y ≤ aux_sym_9065 * o + δ ∧ aux_sym_2804 (aux_sym_10645 y') ≤ δ := by
    intro y hy ho
    obtain ⟨I, hI⟩ := Ext.AuxNs1526.aux_sym_6757 hy.fin
    obtain ⟨y', J, -, aux_sym_5952, hr, hd, hp, -⟩ := hL.fld_834 y R B δ I ∅ hy hI hR hδ hδ1
    have hm : aux_sym_9065 * aux_sym_2804 (aux_sym_10645 y) ≤ aux_sym_9065 * o := mul_le_mul_of_nonneg_left ho hc
    exact ⟨y', I ∪ J, aux_sym_5952, hr, by linarith, hp⟩
  choose f₁ I₁ h₁ using fun i => hrec (ℓ i).1 (aux_sym_8683 i).1 (hpr i).1
  choose f₂ I₂ h₂ using fun i => hrec (ℓ i).2 (aux_sym_8683 i).2 (hpr i).2
  refine ⟨fun i => (f₁ i, f₂ i), Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i), fun i => ?_⟩
  have s₁ : I₁ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hn⟩
  have s₂ : I₂ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hn⟩
  exact ⟨⟨(h₁ i).1.mono s₁, (h₂ i).1.mono s₂⟩, ⟨(h₁ i).2.1, (h₂ i).2.1⟩,
    ⟨(h₁ i).2.2.1, (h₂ i).2.2.1⟩, ⟨(h₁ i).2.2.2, (h₂ i).2.2.2⟩⟩

end aux_sym_10207.AuxNs1824
