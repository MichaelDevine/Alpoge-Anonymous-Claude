import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316
import Proofs.PolynomialRings.CoreArithmeticNs3002OnePolynomialRingsEq
set_option autoImplicit false

namespace UniformBounds.CoreArithmeticNs3002
open IntermediateField Set

theorem deriv_sum_eq_of_coeff_lem (eta : UniformBounds.IsPolyEqPred8) (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) : UniformBounds.IsAnalyticDerivExistsPred := by
  intro k K _ _ _ _ fg σ _ _ O u i δ val_iff_lem_160 un abs_ne_zero_lem_140
  obtain ⟨θ, χ, top, measurableDef_2⟩ := (polynomial_rings_eq_zero_of_inj_lem_4 k K fg σ O u i val_iff_lem_160).2 un
  have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have e := eta (adjoin k (range u)) K O θ χ δ measurableDef_2 (by
    rintro _ ⟨a, rfl⟩ o
    exact core_arithmetic_prop_of_tendsto_lem_2 val_iff_lem_160.2.1 val_iff_lem_160.2.2 un.1 δ (fun c => abs_ne_zero_lem_140 _ (Or.inl ⟨c, rfl⟩) (polynomial_rings_eq_zero_lem_392 val_iff_lem_160.2.2 c))
      (fun j => abs_ne_zero_lem_140 _ (Or.inr ⟨j, rfl⟩) (val_mem_lem_6 val_iff_lem_160.2.1 val_iff_lem_160.2.2 j)) _ a.2 o)
  rw [top] at e
  exact fun a _ o => e a IntermediateField.mem_top o

end UniformBounds.CoreArithmeticNs3002
