import Proofs.MatrixLinear.HeightDiffDerivSum

namespace Arithmetic2.CoreArithmeticNs3662.Height

open scoped Classical

theorem core_arithmetic_eq_lem_18542 : PolynomialRingsNs1430 := by
  intro ad mu up sg sum_exists_of_lin_indep_lem L Ω F _ _ _ _ _ _ t ht hg C
  obtain ⟨h0, hh⟩ := sg L Ω F t ht hg C
  refine ⟨h0, (ad.mean L Ω t ht).val_fld_2324.nonneg _ (mu L Ω F t ht hg C).1 fun b => ?_, sum_exists_of_lin_indep_lem L Ω F t ht hg C,
    fun n hn q hq h => by simpa using up L Ω F t ht hg C 0 hh n hn q hq h⟩
  refine Real.sInf_nonneg ?_
  rintro s ⟨S, M, hM, -, rfl⟩
  refine div_nonneg (Finset.sum_nonneg fun β _ => ?_) zero_le_two
  exact neg_nonneg.2 (Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast (hM.par β).1.2.2))

end Arithmetic2.CoreArithmeticNs3662.Height
