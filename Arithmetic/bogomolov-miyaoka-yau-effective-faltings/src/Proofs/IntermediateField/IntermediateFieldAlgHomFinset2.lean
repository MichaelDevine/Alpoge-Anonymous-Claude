import Proofs.General.AuxDefs32
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq15

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IntermediateField Module

open Classical in
theorem aux_lem_16637 (_h : AuxStruct180) : auxDef_13867 := by
  intro K L _ _ _ _ _ _ x tr
  have := aux_lem_9664 tr
  have : CharZero K⟮x⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨d, aux_sym_1538⟩ := derivation_eq_lem_39 (k := K) tr
  have hd : d ≠ 0 := fun e => by simp [e] at aux_sym_1538
  obtain ⟨C, hC⟩ := exists_of_derivation_lem_6 hd
  have deg := (hC.aux_decl_273 hd).aux_sym_377.1
  refine ⟨(C.support.filter fun P => P.1 x ≤ 1).image fun P => P.ev x, fun T A hA => ?_⟩
  have aux_sym_10768 := AuxNs2530.finrank_card_eq_of_derivation_lem tr hd aux_sym_1538 hC T A hA
  have split : C.degree = ∑ P ∈ A, C P + ∑ P ∈ C.support \ A, C P := by
    rw [Finsupp.degree_apply, ← Finset.sum_inter_add_sum_sdiff C.support A]
    congr 1
    exact Finset.sum_subset Finset.inter_subset_right fun P hA hP =>
      Finsupp.notMem_support_iff.1 fun h => hP (Finset.mem_inter.2 ⟨h, hA⟩)
  have fin : ∀ P ∉ A, P.1 x ≤ 1 := fun P hP => not_lt.1 fun c => hP ((hA P).2 (.inl c))
  have nn : ∀ P ∈ C.support \ A, 0 ≤ C P := fun P hP => by
    rw [AuxNs2530.eq_of_derivation_lem_622 hd aux_sym_1538 tr hC]
    have := AuxNs2530.aux_lt_lem_298 tr (fin P (Finset.mem_sdiff.1 hP).2)
    omega
  refine ⟨by linarith [Finset.sum_nonneg nn], fun h0 => ?_⟩
  have z : ∑ P ∈ C.support \ A, C P = 0 := Finset.sum_eq_zero fun P hP => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hP
    exact absurd ((hA P).2 (.inr (h0 (Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨h1, fin P h2⟩, rfl⟩)))) h2
  linarith

end aux_sym_5167.AuxNs99
