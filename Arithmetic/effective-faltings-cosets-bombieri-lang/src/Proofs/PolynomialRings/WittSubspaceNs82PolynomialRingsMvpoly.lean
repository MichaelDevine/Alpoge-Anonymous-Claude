import Proofs.WittSubspace.WittSubspaceNs82MvpolyPolyFinrank

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F

namespace PolynomialRingsNs1954

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_996 (hA : PolynomialRingsNs1438) (hS : MvpolyPolyStruct60) (j : 𝓞 F)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : Squarefree (map (algebraMap (𝓞 F) F) G)) :
    Squarefree (map (algebraMap (𝓞 F) F) (wittSubspaceDef_454 j G)) := by
  rw [(hA (𝓞 F) j G).2.2.2.1 F (algebraMap (𝓞 F) F)]
  exact hS F _ _ hG

theorem polynomial_rings_eq_of_mvpoly_poly_lem_428 (hSc : AbelianHeightsNs418) (h_eq_hyp_9522 : MvpolyPolyStruct32) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (hG : G.IsHomogeneous q) (a b num den : 𝓞 F) (j : ℕ) (hb : b ≠ 0)
    (hden : den ≠ 0) (matrix_linear_exists_lem_288 : (num - j * den) * b = den * a) :
    IsPrimeSpectrumIdealNormIdealLtPred10 q (wittSubspaceDef_454 (j : 𝓞 F) G) num den = IsPrimeSpectrumIdealNormIdealLtPred10 q G a b := by
  have h := h_eq_hyp_9522 F q G j (num - j * den) den
  rw [sub_add_cancel] at h
  rw [h]
  exact hSc F q G a b (num - j * den) den hG hb hden matrix_linear_exists_lem_288

theorem log_le_lem_1170 (d q : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    0 ≤ B + q * Real.log (2 * (d + q + 1)) + Real.log (q + 1) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h₁ : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h₂ : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  positivity

end PolynomialRingsNs1954

open PolynomialRingsNs1954 in
theorem coeff_ne_zero_lem_52 : PolynomialRingsNs1954 := by
  intro h_step_hyp_29500 h_step_hyp_53560 hA hS hSc h_eq_hyp_9522 h_step_hyp_43338 h_step_hyp_31214 h_eq_hyp_244 h_step_hyp_30744 F _ _ q r G B a b hq hr hG hsq hB hcoeff hb zmodDef_48
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    exact zmodDef_48 (by simp [coeffSumDef_4])
  obtain ⟨num, den, j, matrix_linear_exists_lem_288, hden, hy, hlead, h_coeff_eq_hyp_18, h_step_hyp_14294, hnum, h_step_hyp_44302, hgcd⟩ :=
    h_step_hyp_29500 F q G B a b h_ne_zero_hyp_1506 hG hB hcoeff hb zmodDef_48
  have hG' : (wittSubspaceDef_454 (j : 𝓞 F) G).IsHomogeneous q := (hA (𝓞 F) (j : 𝓞 F) G).1 q hG
  have h_sqrt_le_hyp_24 := polynomial_rings_prop_of_mvpoly_poly_lem_996 hA hS (j : 𝓞 F) G hsq
  obtain ⟨h_step_hyp_61374, du, abs_lt_lem_58, hΔ, hdisc, h_log_nat_deg_le_hyp⟩ :=
    h_step_hyp_53560 F q (wittSubspaceDef_454 (j : 𝓞 F) G) _ (by omega) hG' h_sqrt_le_hyp_24 hlead (log_le_lem_1170 _ q B hB) h_coeff_eq_hyp_18
  obtain ⟨ζ, α, s, hs, h_step_hyp_54938, h_step_hyp_47568, h_norm_lt_hyp_26, hα⟩ := h_step_hyp_43338 F r (by omega) _ hy
  obtain ⟨u, n, y₂, hn, h_step_hyp_5846, hsplit, core_arithmetic_le_lem_6836, h_eq_hyp_1620⟩ := h_eq_hyp_244 F r hr _ hy
  obtain ⟨polynomialRingsDef_692, tb, M₀, hM, h_step_hyp_22856, h_step_hyp_31240, h_step_hyp_4302⟩ := h_step_hyp_30744 F num den hden
  have h_integral_hyp_2 := h_step_hyp_31214 F q (wittSubspaceDef_454 (j : 𝓞 F) G) num den hden hy
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_428 hSc h_eq_hyp_9522 q G hG a b num den j hb hden matrix_linear_exists_lem_288] at h_integral_hyp_2
  refine ⟨⟨num, den, j, ζ, α, s, u, n, y₂, polynomialRingsDef_692, tb, M₀, h_step_hyp_61374, du, abs_lt_lem_58⟩, ?_⟩
  exact
    { schemes_curves_eq_lem_44 := matrix_linear_exists_lem_288
      sum_ne_zero_of_abs_lem := h_step_hyp_54938
      split := hsplit
      artin_galois_eq_lem_1140 := h_step_hyp_22856
      matrix_linear_eq_lem_10600 := hdisc
      artin_galois_ne_zero_of_matrix_det_lem := hden
      schemes_curves_iff_lem_148 := hy
      val_fld_1806 := ⟨hs, hn, hM, hΔ⟩
      witt_subspace_ne_zero_lem_16 := hlead
      IsMvpolyPolySuppLePred16 := hG'
      coeff := h_coeff_eq_hyp_18
      prop_fld_508 := h_log_nat_deg_le_hyp
      inf_place_finrank_fld := h_step_hyp_14294
      finrank_log_le_fld := hnum
      prop_fld_634 := h_step_hyp_44302
      ideal_norm_ideal_le_fld := hgcd
      core_arithmetic_eq_lem_21184 := h_step_hyp_47568
      finrank_le_fld_2 := h_norm_lt_hyp_26
      finrank_le_fld_6 := hα
      finrank_log_le_fld_2 := h_step_hyp_5846
      prop_fld_2160 := core_arithmetic_le_lem_6836
      ideal_le_fld := h_eq_hyp_1620
      radical := h_integral_hyp_2
      log_abs_le_fld := h_step_hyp_31240
      finrank_le_fld_4 := h_step_hyp_4302 }

end Arithmetic2.WittSubspaceNs82
