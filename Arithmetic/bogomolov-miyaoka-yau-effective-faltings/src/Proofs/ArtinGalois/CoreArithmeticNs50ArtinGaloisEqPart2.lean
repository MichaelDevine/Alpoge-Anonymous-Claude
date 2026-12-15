import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452
import Proofs.ArtinGalois.ArtinGaloisNs1116ArtinGaloisEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IntermediateField Module

open Classical in
theorem artin_galois_eq_lem_5168 (_h : CoreArithmeticStruct264) : IsTendstoNeZeroPred4 := by
  intro K L _ _ _ _ _ _ x tr
  have := separable_exists_lem_6 tr
  have : CharZero K⟮x⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨d, core_arithmetic_eq_lem_3242⟩ := polynomial_rings_eq_lem_6832 (k := K) tr
  have hd : d ≠ 0 := fun e => by simp [e] at core_arithmetic_eq_lem_3242
  obtain ⟨C, hC⟩ := schemes_curves_exists_lem_208 hd
  have deg := (hC.abelianHeightsDef_12 hd).deg_ne_lem.1
  refine ⟨(C.support.filter fun P => P.1 x ≤ 1).image fun P => P.ev x, fun T A hA => ?_⟩
  have coreArithmeticDef_2880 := ArtinGaloisNs1116.finrank_card_sum_mem_lem tr hd core_arithmetic_eq_lem_3242 hC T A hA
  have split : C.degree = ∑ P ∈ A, C P + ∑ P ∈ C.support \ A, C P := by
    rw [Finsupp.degree_apply, ← Finset.sum_inter_add_sum_sdiff C.support A]
    congr 1
    exact Finset.sum_subset Finset.inter_subset_right fun P hA hP =>
      Finsupp.notMem_support_iff.1 fun h => hP (Finset.mem_inter.2 ⟨h, hA⟩)
  have fin : ∀ P ∉ A, P.1 x ≤ 1 := fun P hP => not_lt.1 fun c => hP ((hA P).2 (.inl c))
  have nn : ∀ P ∈ C.support \ A, 0 ≤ C P := fun P hP => by
    rw [ArtinGaloisNs1116.core_arithmetic_eq_lem_20298 hd core_arithmetic_eq_lem_3242 tr hC]
    have := ArtinGaloisNs1116.artin_galois_ne_zero_lem_160 tr (fin P (Finset.mem_sdiff.1 hP).2)
    omega
  refine ⟨by linarith [Finset.sum_nonneg nn], fun h0 => ?_⟩
  have z : ∑ P ∈ C.support \ A, C P = 0 := Finset.sum_eq_zero fun P hP => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hP
    exact absurd ((hA P).2 (.inr (h0 (Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨h1, fin P h2⟩, rfl⟩)))) h2
  linarith

end Arithmetic2.CoreArithmeticNs50
