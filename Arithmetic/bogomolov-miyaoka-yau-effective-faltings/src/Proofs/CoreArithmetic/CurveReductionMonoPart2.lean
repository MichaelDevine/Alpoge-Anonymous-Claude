module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticExistsPart2
public import Proofs.PolynomialRings.CurveReductionMvpolyPolyCoeff

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField IsDedekindDomain AbcStatement Module

private lemma HasPlaneModel.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : HasPlaneModel F K n B) (hB : B ≤ B') : HasPlaneModel F K n B' := by
  obtain ⟨z, G, hz, hG, h_step_hyp_24340, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622⟩ := h
  exact ⟨z, G, hz, hG, h_step_hyp_24340, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622.trans hB⟩

theorem core_arithmetic_eq_lem_314 (h : WittSubspaceNs10) : IsPolynomialRingsExistsPred362 := by
  intro g d hg
  obtain ⟨c, C, -, hadm⟩ := h.core_arithmetic_exists_lem_66 (d := d) hg
  obtain ⟨C', hC', matrix_linear_eq_lem_7668⟩ := polynomial_rings_le_lem_254 hg d
  refine ⟨C' * max 1 C * (1 + Real.log c.factorial), ?_⟩
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', h_step_hyp_31768, h_eventually_hyp_156, hsize⟩ := prime_spectrum_ideal_log_le_lem c S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    matrix_linear_prop_of_prime_spectrum_finrank_lem hg F hd K L hgen S' fun l hl => hS l fun h => hl (h_step_hyp_31768 h)
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := hadm (SchemesCurvesNs262.mk F K L hd hgen x hx S' r) h_eventually_hyp_156 ⟨J, e, he⟩
  refine (matrix_linear_eq_lem_7668 _ _ e' matrix_linear_eq_zero_lem_1192.toCoreArithmeticNs10).mono ?_
  have h1 := abelian_heights_le_of_prime_spectrum_lem_32 S'
  have hmax : max 1 (C * conductorSize F S') ≤ max 1 C * conductorSize F S' :=
    max_le (by nlinarith [le_max_left 1 C]) (by nlinarith [le_max_right 1 C])
  calc C' * max 1 (C * conductorSize F S') ≤ C' * (max 1 C * conductorSize F S') :=
        mul_le_mul_of_nonneg_left hmax hC'
    _ ≤ C' * (max 1 C * ((1 + Real.log c.factorial) * conductorSize F S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize (by positivity)) hC'
    _ = C' * max 1 C * (1 + Real.log c.factorial) * conductorSize F S := by ring

end Arithmetic2.CurveReduction
