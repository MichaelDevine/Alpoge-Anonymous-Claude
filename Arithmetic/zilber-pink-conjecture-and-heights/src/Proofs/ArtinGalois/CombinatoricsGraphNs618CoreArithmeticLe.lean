module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbelianHeights2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.MatrixLinear.CoreArithmeticNs3200MatrixSumIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

namespace ArtinGaloisNs2324

theorem core_arithmetic_le_lem_6378 {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have h_le_hyp_12394 : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have h_step_hyp_56404 : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have diff_on_diff_exists_lem_8 : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [h_step_hyp_56404]; exact Real.log_le_log (by positivity) hsq
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)

theorem log_abs_le_lem_158 {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have h_ne_zero_hyp_608 : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have core_arithmetic_mem_lem_832 : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg core_arithmetic_mem_lem_832 hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h_ne_zero_hyp_608 hn2) core_arithmetic_mem_lem_832
  have h_le_hyp_3232 : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right h_le_hyp_3232 (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have mvpoly_poly_eq_lem_1986 : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have polynomial_rings_eq_lem_4406 : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have h_le_hyp_15378 : 0 ≤ n * l := mul_nonneg (by linarith) h_ne_zero_hyp_608
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end ArtinGaloisNs2324

theorem artin_galois_le_lem_1374 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.PolynomialRingsNs1248 →
      -h.sumDef_304 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) ≤ -h.sumDef_304 (E.matrix_linear_le_lem_2438 e e) + logSumDef_24 h c E Hp := by
  obtain ⟨artinGaloisDef_1328, prop_fld_2202, hreg⟩ := ArtinGaloisNs850.matrix_le_lem_20 h
  have core_arithmetic_exists_lem_828 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_step_hyp_40126 : 0 ≤ Real.log artinGaloisDef_1328 := Real.log_nonneg prop_fld_2202
  refine ⟨2 * Real.log artinGaloisDef_1328 + 8 * Real.log (Fintype.card h.D) + 10, by positivity,
    fun {k} E p Hp _ hHp h1 h2 e he1 matrix_linear_eq_lem_6442 => ?_⟩
  have hw : h.W.ConvexMeasureNs104 (E.matrix_linear_le_lem_2438 e e) := (E.toData2.matrix_linear_prop_lem_1748 (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := ConvexMeasureNs2026.matrixDef_770 p e
  have htF : (toF t : Matrix Unit (Fin e) L) = ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, ConvexMeasureNs2026.matrixDef_770]
  have h_le_hyp_9732 : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have h_step_hyp_7268 : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, ConvexMeasureNs2026.matrixDef_770]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have h_step_hyp_58122 := hreg t _ h_step_hyp_7268
  have h_le_hyp_1950 : 0 < artinGaloisDef_1328 * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have core_arithmetic_eq_lem_15176 := h.toExt.log_card_le_of_matrix_lem (E.matrix_linear_le_lem_2438 e e) hw t h_le_hyp_1950 h_step_hyp_58122
  rw [htF] at core_arithmetic_eq_lem_15176
  have hk : h.W.ConvexMeasureNs104 (E.matrix_linear_le_lem_2438 e e ⊓ (⊥ : h.W.M.Sub Unit).tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) :=
    CoreArithmeticNs170.ConvexMeasureNs104.inf hw (CoreArithmeticNs170.ConvexMeasureNs104.comap _ (CoreArithmeticNs170.ConvexMeasureNs104.bot _))
  have hK := h.toExt.artin_galois_le_lem_2254 _ hk
  have hτ : 0 ≤ h.A.tau_2 (matrixDef_8 h.ω t) (h.e (Fin e) (E.matrix_linear_le_lem_2438 e e)) / Fintype.card h.D :=
    div_nonneg (CoreArithmeticNs3200.matrix_le_lem_216 _ (h.finrank_prop_lem_20 _ hw)) (Nat.cast_nonneg _)
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ ConvexMeasureNs826.matrixLinearDef_900 (⊤ : h.W.M.Sub Unit) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top
      _ = 1 := by rw [ConvexMeasureNs826.card_eq_lem_38, h.W.mass]; simp
  have h_log_le_hyp_632 : Real.log (artinGaloisDef_1328 * (Hp : ℝ) ^ (e - 1)) = Real.log artinGaloisDef_1328 + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have h_log_le_hyp_270 : 0 ≤ Real.log (artinGaloisDef_1328 * (Hp : ℝ) ^ (e - 1)) := by
    rw [h_log_le_hyp_632]; have := Real.log_nonneg h_le_hyp_9732; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at core_arithmetic_eq_lem_15176
  push_cast at core_arithmetic_eq_lem_15176
  have h_step_hyp_14068 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have h_le_hyp_1782 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have matrix_linear_eq_lem_4016 : (e : ℝ) ≤ 2 * E.PolynomialRingsNs1248 := by exact_mod_cast matrix_linear_eq_lem_6442
  have h_le_hyp_1666 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, h_le_hyp_696⟩ := ArtinGaloisNs2324.core_arithmetic_le_lem_6378 matrix_linear_eq_lem_4016 h_le_hyp_1666 h_step_hyp_14068 h_le_hyp_1782
  have ideal_iff_lem_88 : coreArithmeticDef_2634 (e + 1) ≤ 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1))) := by
    unfold coreArithmeticDef_2634; push_cast; exact h_le_hyp_696
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have h_log_le_hyp_358 : 0 ≤ Real.log Hp := Real.log_nonneg h_le_hyp_9732
  have h_mem_hyp_3654 : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem h_log_le_hyp_358
  have h_step_hyp_6798 : ConvexMeasureNs826.matrixLinearDef_900 ((E.matrix_linear_le_lem_2438 e e).map (ConvexMeasureNs2026.matrixDef_770 ((p.1 : L), (p.2 : L)) e)) *
      Real.log (artinGaloisDef_1328 * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (artinGaloisDef_1328 * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg h_log_le_hyp_270
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) core_arithmetic_exists_lem_828
  have h_eq_hyp_8302 : Real.log artinGaloisDef_1328 + 2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.PolynomialRingsNs1248 : ℝ) + 1)))) +
      4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      logSumDef_24 h (2 * Real.log artinGaloisDef_1328 + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [artin_galois_eq_lem_10340]
    unfold abelianHeightsDef_2
    exact ArtinGaloisNs2324.log_abs_le_lem_158 (by linarith) hℓ (log_sum_le_lem_48 h E) h_step_hyp_40126 core_arithmetic_exists_lem_828 h_log_le_hyp_358
  linarith [h_log_le_hyp_632]

end AnalyticZeroFree.Field.ArtinGaloisNs2278.ArtinGaloisNs436
