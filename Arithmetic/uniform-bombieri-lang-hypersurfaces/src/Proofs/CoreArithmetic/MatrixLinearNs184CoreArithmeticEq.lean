import Mathlib
import Proofs.WittSubspace.AbelianHeightsNs16PolynomialRingsNs244
import Proofs.MatrixLinear.MatrixLinearNs184MatrixExists184
import Proofs.PolynomialRings.MatrixLinearNs184NatDegLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial Height

theorem C.core_arithmetic_eq_lem_1946 : AbelianHeightsNs16.PolynomialRingsNs1868 := by
  intro L ι κ _ _ _ row J c matrix_eq_zero_lem_168 hR hc h_eq_hyp_9468
  obtain ⟨c', hc', hk, hh⟩ := PolynomialRingsNs1868 row J matrix_eq_zero_lem_168 hR ⟨c, hc, h_eq_hyp_9468⟩
  refine ⟨c', hc', hk, hh.trans ?_⟩
  have h1 := C.Siegel.log_le_lem_1118 (Fintype.card κ)
  have h0 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  linarith

theorem C.core_arithmetic_eq_lem_19328 : AbelianHeightsNs16.PolynomialRingsNs2338 := by
  intro L _ _ m M U towerBound Z h_submodule_mem_hyp_12 h_step_hyp_30926 hU IsConvexMeasureExistsPred82 hcard
  obtain ⟨WittSubspaceNs304, h_step_hyp_10822, h⟩ := PolynomialRingsNs2338 h_submodule_mem_hyp_12 hU Z (fun z hz => (IsConvexMeasureExistsPred82 z hz).1) (fun z hz => (IsConvexMeasureExistsPred82 z hz).2) hcard
  exact ⟨WittSubspaceNs304, h_step_hyp_10822, fun z hz h_abs_hyp_52 => by simpa using h z hz h_abs_hyp_52⟩

theorem C.core_arithmetic_eq_lem_9412 : AbelianHeightsNs16.PolynomialRingsNs2174 := by
  intro L _ m E G B₀ B₁ h_step_hyp_60380 B₁' hG h0 h1 h_deriv_hyp_28 h_eq_hyp_8490
  obtain ⟨H, hH, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := PolynomialRingsNs2174 hG B₀ B₁ h_step_hyp_60380 B₁' h0 h1 h_deriv_hyp_28 h_eq_hyp_8490
  refine ⟨H, hH, fun x y hx hy => ?_⟩
  have coeff_ne_zero_of_val_lem : B₁.eval x ^ m * B₁'.eval y ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  show evalEval x y H = 0 ↔ evalEval (B₀.eval x / B₁.eval x) (h_step_hyp_60380.eval y / B₁'.eval y) G = 0
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12 x y hx hy, mul_eq_zero, or_iff_right coeff_ne_zero_of_val_lem]

theorem C.core_arithmetic_eq_lem_8320 : AbelianHeightsNs16.ArtinGaloisNs1898 := by
  intro L _ m CoreArithmeticNs1748 h_eq_hyp_1070 prod_prop_lem
  obtain ⟨⟨F, hcard, hF, -, -, hcov, h_mem_hyp_2010⟩, ⟨S, hS, h_sum_hyp_82⟩, -⟩ := ArtinGaloisNs1898 h_eq_hyp_1070 prod_prop_lem
  refine ⟨⟨F, hcard, fun z hz => ?_, fun towerBound h_submodule_mem_hyp_12 => ⟨(hF towerBound h_submodule_mem_hyp_12).2.1, fun Z IsConvexMeasureExistsPred82 h1 h2 hc =>
    h_mem_hyp_2010 towerBound h_submodule_mem_hyp_12 Z (fun z hz => IsConvexMeasureExistsPred82 z (Finset.mem_coe.mp hz)) h1 h2 hc⟩⟩, S, hS,
    fun x hx h0 => hx (h_sum_hyp_82 x h0)⟩
  obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.mp (hcov (show z ∈ polyAbsDef CoreArithmeticNs1748 from hz))
  exact ⟨f, hf, hzf⟩

end MatrixLinearNs184
