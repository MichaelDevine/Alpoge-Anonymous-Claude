import Proofs.TensorLiouville.LinearRecurrenceNs130SeparableAbsExists
import Proofs.LinearRecurrence.LinearRecurrenceNs130ComputableSurjCoeff

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_eq_lem_24184 : IsWittSubspaceEqPred522 := by
  intro hL hF B γ k d φ f u hB hk hφ hf he hN
  obtain ⟨b, x, H⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_58 hF hB hk hφ hf he
  obtain ⟨Δ, hΔ, hloc⟩ := separable_abs_exists_lem H.cofinite
  obtain ⟨hS, IsPolyCoeffNatDegLePred6⟩ := hloc.tensor_liouville_eq_of_nat_deg_lem hΔ hk H.natDegree
  refine ⟨Δ, x, hS, IsPolyCoeffNatDegLePred6, H.point, fun y hy => H.polynomial_rings_eq_zero_lem_8 hy, fun h => ⟨?_, H.lin_indep_matrix_det_exists_lem hL.matrix_linear_prop_of_norm_lem_16 hS hloc hN⟩⟩
  rintro ⟨y, hy⟩
  obtain ⟨absDef_164, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := H.core_arithmetic_prop_lem_50 Δ y
  refine ⟨(hL.matrix_linear_prop_of_norm_lem_16 1 _ _ hS).2.2.1 _ _ absDef_164 fun z hz => (hy z hz).symm, fun β => ?_⟩
  obtain ⟨r, hr, M, hM⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 β
  exact ⟨r, hr, M, fun z hz => (hy z ⟨mem_univ _, hz.2⟩).symm ▸ hM z hz⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
