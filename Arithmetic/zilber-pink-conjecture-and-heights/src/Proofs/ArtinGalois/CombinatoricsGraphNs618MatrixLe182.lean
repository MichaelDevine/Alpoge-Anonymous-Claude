module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbelianHeights2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogPrimeLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois650
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldMatrix46
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMapsMatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart9
public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436.ArtinGaloisNs1634.ArtinGaloisNs1458
open PlacedTensorLiouville

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

namespace ArtinGaloisNs1168

theorem matrix_le_lem_182 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ) : h.W.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) := by
  unfold ConvexMeasureNs2026.Data2.polynomialRingsDef_1168
  exact ConvexMeasureNs2026.MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun v =>
    CoreArithmeticNs170.ConvexMeasureNs104.map _ (ConvexMeasureNs2026.CoreArithmeticNs2876.matrix_linear_prop_lem_1896 fun _ => (E.fin v).2 _)

theorem matrix_prop_lem_28 {ι κ : Type} (t : Matrix κ ι ℤ) {N : ℝ} (hN : 0 ≤ N) (ht : IsAbsMatrixLePred (matrixMatrixDef_262 ℚ t) N) :
    IsAbsMatrixLePred (matrixDef_8 h.b (toF (toCoreArithmeticNs16 t : Matrix κ ι (𝓞 L)) : Matrix κ ι L)) N := by
  intro p q
  have e1 : (toF (toCoreArithmeticNs16 t : Matrix κ ι (𝓞 L)) : Matrix κ ι L) p.1 q.1 = ((t p.1 q.1 : ℤ) : L) := by
    simp [toF, toCoreArithmeticNs16]
  simp only [matrixDef_8, e1]
  rw [← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs
  · simpa using ht p.1 q.1
  · simpa using hN

theorem matrix_log_card_le_lem {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e e' : ℕ) :
    h.A.tau_2 (matrixDef_8 h.ω (toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e e') : Matrix _ _ (𝓞 L)))
        (h.e _ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e' - e + 1) => E.polynomialRingsDef_1168 e)) / Fintype.card h.D ≤
      ((e' - e + 1 : ℕ) : ℝ) * -h.sumDef_304 (E.polynomialRingsDef_1168 e) +
        (2 * coreArithmeticDef_2634 (e * (e' - e + 1) + e') +
          2 * (((e * (e' - e + 1) : ℕ) : ℝ) + (e' : ℝ)) * Real.log (Fintype.card h.D)) := by
  have hG := matrix_le_lem_182 h E e
  have hS : h.W.ConvexMeasureNs104 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e' - e + 1) => E.polynomialRingsDef_1168 e) := convex_measure_prop_lem_1702 h _ fun _ => hG
  have hN := matrix_prop_lem_28 h (CombinatoricsGraphSumsNs.matrixDef_46 e e') zero_le_one (CombinatoricsGraphSumsNs.matrix_coeff_lt_lem_2 e e')
  have core_arithmetic_eq_lem_15176 := h.toExt.log_card_le_of_matrix_lem _ hS (toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e e') : Matrix _ _ (𝓞 L)) one_pos hN
  have hk := h.toExt.artin_galois_le_lem_2254 _ (CoreArithmeticNs170.ConvexMeasureNs104.inf hS (CoreArithmeticNs170.ConvexMeasureNs104.comap
    (toF (toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) (CoreArithmeticNs170.ConvexMeasureNs104.bot _)))
  have hi := h.toExt.artin_galois_le_lem_2254 _ (CoreArithmeticNs170.ConvexMeasureNs104.map
    (toF (toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) hS)
  have hpi := sum_eq_lem_1914 h (fun _ : Fin (e' - e + 1) => E.polynomialRingsDef_1168 e) fun _ => hG
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_prod, Fintype.card_fin] at core_arithmetic_eq_lem_15176
  rw [hpi] at core_arithmetic_eq_lem_15176
  linarith

theorem log_le_lem_1178 {m : ℕ} {n H : ℝ} (hm1 : 1 ≤ (m : ℝ)) (hm : (m : ℝ) ≤ 4 * n ^ 2) (hn : 1 ≤ n) (hH : 1 ≤ H) :
    coreArithmeticDef_2634 m ≤ 3 * (m : ℝ) * Real.log (2 * H * n) := by
  unfold coreArithmeticDef_2634
  have h_le_hyp_4158 : 0 < 2 * (m : ℝ) := by linarith
  have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h_le_hyp_10888 : n ≤ H * n := by nlinarith
  have h_le_hyp_13328 : n ^ 3 ≤ (H * n) ^ 3 := pow_le_pow_left₀ (by linarith) h_le_hyp_10888 3
  have hb : 2 * (m : ℝ) ≤ (2 * H * n) ^ 3 := by
    have : (2 * H * n) ^ 3 = 8 * (H * n) ^ 3 := by ring
    rw [this]; nlinarith
  have hl := Real.log_le_log h_le_hyp_4158 hb
  rw [Real.log_pow] at hl
  push_cast at hl
  have hm0 : (0 : ℝ) ≤ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hm0]

theorem artin_galois_le_lem_1394 {x e ld S MatrixLinearNs1324 m h_step_hyp_34464 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (matrix_linear_eq_lem_6442 : e ≤ 2 * x) (h_diff_hyp_84 : 0 ≤ ld)
    (hS : 0 ≤ S) (h_step_hyp_54720 : 1 / 2 ≤ MatrixLinearNs1324) (hm : m = e * (2 * x + 1) + (e + 2 * x)) (ideal_iff_lem_88 : h_step_hyp_34464 ≤ 3 * m * MatrixLinearNs1324) :
    2 * h_step_hyp_34464 + 2 * m * ld ≤ (24 + 16 * ld) * (x + 1) * (S + (x + 1) ^ 2 * MatrixLinearNs1324) := by
  set n := x + 1 with hn
  have hn1 : 1 ≤ n := by linarith
  have h_le_hyp_3382 : m ≤ 4 * n ^ 2 := by rw [hm]; nlinarith
  have hm0 : 0 ≤ m := by rw [hm]; nlinarith
  have h_step_hyp_532 : 0 ≤ MatrixLinearNs1324 := by linarith
  have h1 : 2 * h_step_hyp_34464 ≤ 24 * n ^ 2 * MatrixLinearNs1324 := by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_3382 h_step_hyp_532]
  have h2 : 2 * m * ld ≤ 8 * n ^ 2 * ld := by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_3382 h_diff_hyp_84]
  have h_step_hyp_17926 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : 24 * n ^ 2 * MatrixLinearNs1324 ≤ 24 * n ^ 3 * MatrixLinearNs1324 := by nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_17926 h_step_hyp_532]
  have h4 : 8 * n ^ 2 * ld ≤ 16 * ld * n ^ 3 * MatrixLinearNs1324 := by
    have a : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right h_step_hyp_17926 h_diff_hyp_84
    have b : 0 ≤ n ^ 3 * ld := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_54720 b]
  have h5 : (24 + 16 * ld) * n ^ 3 * MatrixLinearNs1324 ≤ (24 + 16 * ld) * n * (S + n ^ 2 * MatrixLinearNs1324) := by
    have c0 : 0 ≤ (24 + 16 * ld) * n := by positivity
    have : (24 + 16 * ld) * n * (S + n ^ 2 * MatrixLinearNs1324) = (24 + 16 * ld) * n * S + (24 + 16 * ld) * n ^ 3 * MatrixLinearNs1324 := by
      ring
    rw [this]
    nlinarith [mul_nonneg c0 hS]
  nlinarith

end ArtinGaloisNs1168

open ArtinGaloisNs1168 in
theorem matrix_card_le_lem_10 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.PolynomialRingsNs1248 →
    h.A.tau_2 (matrixDef_8 h.ω (toCoreArithmeticNs16 (CombinatoricsGraphSumsNs.matrixDef_46 e (e + 2 * E.PolynomialRingsNs1248)) : Matrix _ _ (𝓞 L)))
        (h.e _ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun _ : Fin (e + 2 * E.PolynomialRingsNs1248 - e + 1) => E.polynomialRingsDef_1168 e)) / Fintype.card h.D ≤
      logSumDef_24 h c E 1 := by
  obtain ⟨c0, hc0, hg⟩ := artin_galois_le_lem_2966 h
  have h_diff_hyp_84 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨2 * max 1 c0 + (24 + 16 * Real.log (Fintype.card h.D)), by positivity,
    fun {k} E e he1 matrix_linear_eq_lem_6442 => ?_⟩
  have h_norm_lt_hyp_26 := matrix_log_card_le_lem h E e (e + 2 * E.PolynomialRingsNs1248)
  have hc : e + 2 * E.PolynomialRingsNs1248 - e + 1 = 2 * E.PolynomialRingsNs1248 + 1 := by omega
  have matrix_eq_zero_lem_168 : ((e + 2 * E.PolynomialRingsNs1248 - e + 1 : ℕ) : ℝ) = 2 * (E.PolynomialRingsNs1248 : ℝ) + 1 := by rw [hc]; push_cast; ring
  have hK : (((e * (e + 2 * E.PolynomialRingsNs1248 - e + 1) : ℕ) : ℝ) + ((e + 2 * E.PolynomialRingsNs1248 : ℕ) : ℝ)) =
      (e : ℝ) * (2 * E.PolynomialRingsNs1248 + 1) + ((e : ℝ) + 2 * E.PolynomialRingsNs1248) := by rw [hc]; push_cast; ring
  have hM : ((e * (e + 2 * E.PolynomialRingsNs1248 - e + 1) + (e + 2 * E.PolynomialRingsNs1248) : ℕ) : ℝ) =
      (e : ℝ) * (2 * E.PolynomialRingsNs1248 + 1) + ((e : ℝ) + 2 * E.PolynomialRingsNs1248) := by rw [← hK]; push_cast; ring
  rw [matrix_eq_zero_lem_168, hK] at h_norm_lt_hyp_26
  have hR : 1 ≤ E.PolynomialRingsNs1248 := by omega
  have hx : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast hR
  have h_lt_hyp_1600 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have h_step_hyp_54484 : (e : ℝ) ≤ 2 * E.PolynomialRingsNs1248 := by exact_mod_cast matrix_linear_eq_lem_6442
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1) := by nlinarith
  have h_step_hyp_54720 : 1 / 2 ≤ Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have hm1 : (1 : ℝ) ≤ ((e * (e + 2 * E.PolynomialRingsNs1248 - e + 1) + (e + 2 * E.PolynomialRingsNs1248) : ℕ) : ℝ) := by
    rw [hM]; nlinarith
  have h_le_hyp_3382 : ((e * (e + 2 * E.PolynomialRingsNs1248 - e + 1) + (e + 2 * E.PolynomialRingsNs1248) : ℕ) : ℝ) ≤ 4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 := by
    rw [hM]; nlinarith
  have ideal_iff_lem_88 := log_le_lem_1178 hm1 h_le_hyp_3382 (by linarith) hH
  rw [hM] at ideal_iff_lem_88
  have h_finrank_eq_hyp_24 := artin_galois_le_lem_1394 hx h_lt_hyp_1600 h_step_hyp_54484 h_diff_hyp_84 (log_sum_le_lem_48 h E) h_step_hyp_54720 rfl ideal_iff_lem_88
  have val_fld_1074 := hg E e he1 matrix_linear_eq_lem_6442
  have hcop := artin_galois_le_lem_2332 h (c := c0) E (Hp := 1) le_rfl
  have h_lt_hyp_1466 : (0 : ℝ) ≤ 2 * (E.PolynomialRingsNs1248 : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left val_fld_1074 h_lt_hyp_1466
  rw [← artin_galois_eq_lem_4972]
  have hb : logSumDef_24 h (24 + 16 * Real.log (Fintype.card h.D)) E 1 =
      (24 + 16 * Real.log (Fintype.card h.D)) * ((E.PolynomialRingsNs1248 : ℝ) + 1) *
        (∑ v, h.height_2 (E.z v) + ((E.PolynomialRingsNs1248 : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1))) := by
    unfold logSumDef_24; simp
  rw [hb]
  linarith

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436.ArtinGaloisNs1634.ArtinGaloisNs1458
