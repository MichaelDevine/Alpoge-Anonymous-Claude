import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace CoreArithmeticNs2936

theorem core_arithmetic_prop_lem_1000 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} {ω} {f : K}
    {O : ValuationSubring K} (h : IsSumProdExistsPred (L := L) (p := p) O (poly_eq_lem_2 0 ω f)) : f ∈ O := by
  obtain ⟨t, c, y, hc, he⟩ := h
  have matrix_linear_eq_zero_lem_1192 := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0)) he
  simp only [poly_eq_lem_2, map_sum, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul,
    mul_one, Fin.prod_univ_zero, div_one] at matrix_linear_eq_zero_lem_1192
  rw [matrix_linear_eq_zero_lem_1192]
  exact sum_mem fun a _ => hc a

theorem core_arithmetic_prop_lem_2480 {L K : Type} [Field L] [Field K] [Algebra L K]
    (R : Subring K) (hR : R ≤ (algebraMap L K).range) {f : K} (hf : IsIntegral R f) :
    IsAlgebraic L f := by
  let e : L ≃+* (algebraMap L K).range := RingEquiv.ofBijective (algebraMap L K).rangeRestrict
    ⟨fun a b hab => (algebraMap L K).injective (congrArg Subtype.val hab),
      (algebraMap L K).rangeRestrict_surjective⟩
  have hcomp : (algebraMap L K).comp (e.symm.toRingHom.comp (Subring.inclusion hR)) =
      (RingHom.id K).comp (algebraMap R K) := by
    ext x
    have := congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hR x))
    exact this
  exact (IsIntegral.map_of_comp_eq _ _ hcomp hf).isAlgebraic

end CoreArithmeticNs2936

theorem CoreArithmeticNs2936 : MatrixLinearNs2902 := by
  intro L K _ _ _ p ω f h
  have hmem : f ∈ (⨅ V : {V : ValuationSubring K //
      ((algebraMap L K).range : Set K) ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact CoreArithmeticNs2936.core_arithmetic_prop_lem_1000 (h V fun a => hV ⟨a, rfl⟩)
  rw [iInf_valuationSubring_superset] at hmem
  exact CoreArithmeticNs2936.core_arithmetic_prop_lem_2480 _ (Subring.closure_le.2 le_rfl) hmem

end Arithmetic2.PolynomialRingsNs1682
