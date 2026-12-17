import Proofs.MvPolynomial.MvpolyPolyLaurentNeZero2
import Proofs.MvPolynomial.MvpolyPolyLaurentExists2

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_31292 : auxDef_4399 := by
  intro hL hF B γ k d φ f u hB hk hφ hf he hN
  obtain ⟨b, x, H⟩ := complex_lem_196 hF hB hk hφ hf he
  obtain ⟨Δ, hΔ, hloc⟩ := ne_zero_of_eventually_lem H.cofinite
  obtain ⟨hS, aux_sym_8921⟩ := hloc.eq_of_poly_lem_169 hΔ hk H.natDegree
  refine ⟨Δ, x, hS, aux_sym_8921, H.point, fun y hy => H.aux_eq_zero_lem_13 hy, fun h => ⟨?_, H.aux_lem_426 hL.aux_sym_11016 hS hloc hN⟩⟩
  rintro ⟨y, hy⟩
  obtain ⟨aux_sym_3024, aux_sym_7917⟩ := H.aux_lem_561 Δ y
  refine ⟨(hL.aux_sym_11016 1 _ _ hS).2.2.1 _ _ aux_sym_3024 fun z hz => (hy z hz).symm, fun β => ?_⟩
  obtain ⟨r, hr, M, hM⟩ := aux_sym_7917 β
  exact ⟨r, hr, M, fun z hz => (hy z ⟨mem_univ _, hz.2⟩).symm ▸ hM z hz⟩

end aux_sym_5167.aux_sym_7962.AuxNs5282
