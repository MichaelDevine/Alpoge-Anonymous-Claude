module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1402

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2980 {x : ℝ} (hx : 2 ≤ x) : (x + 1) * x ≤ x ^ 6 := by
  have h4 : (2 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have core_arithmetic_eq_lem_23628 : x ^ 6 = x ^ 4 * x ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg x)]

theorem abelian_heights_le_lem_230 (β₀ A a : ℝ) (K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      3 * Real.log ArtinGaloisNs846.sc.lo + Real.log Q + ArtinGaloisNs846.sc.n * R.coreArithmeticDef_826 * (((ArtinGaloisNs846.K + 2 : ℕ) : ℝ) + 4) ≤
        Real.log ArtinGaloisNs846.x ^ 2 := by
  refine ⟨max 2 (Real.exp (3 * |B| + Real.log K₀ + 1)), ?_⟩
  intro ArtinGaloisNs846 R hx
  have hx2 : (2 : ℝ) ≤ ArtinGaloisNs846.x := (le_max_left _ _).trans hx
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hl : 3 * |B| + Real.log K₀ + 1 ≤ Real.log ArtinGaloisNs846.x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (le_max_right _ _).trans hx
  have hK₀ : 0 ≤ Real.log (K₀ : ℝ) := Real.log_natCast_nonneg K₀
  have hB : 0 ≤ |B| := abs_nonneg B
  have val_fld_1682 : 1 ≤ Real.log ArtinGaloisNs846.x := by linarith
  have hs := ArtinGaloisNs846.prime_val_lt_lem_2
  have hT : (100 : ℝ) ≤ ArtinGaloisNs846.sc.T := ArtinGaloisNs846.sc.artin_galois_le_lem_1846
  have hh : 1 ≤ ArtinGaloisNs846.h := by
    have : (1 : ℝ) ≤ ArtinGaloisNs846.sc.T ^ c := one_le_pow₀ (by linarith)
    linarith [hs.prop_fld_1688]
  have h_le_hyp_3136 : 1 ≤ ArtinGaloisNs846.sc.lo := by
    have : (1 : ℝ) ≤ (ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T) ^ c := one_le_pow₀ (by nlinarith)
    linarith [hs.convex_measure_le_lem_1784]
  have hlo : Real.log ArtinGaloisNs846.sc.lo ≤ |B| * Real.log ArtinGaloisNs846.x :=
    calc Real.log ArtinGaloisNs846.sc.lo ≤ Real.log ArtinGaloisNs846.sc.Y := Real.log_le_log (by linarith) ArtinGaloisNs846.sc.combinatorics_graph_le_lem_1604
      _ ≤ B * Real.log ArtinGaloisNs846.x := hs.log_le_fld_68
      _ ≤ |B| * Real.log ArtinGaloisNs846.x := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hQ : Real.log (Q : ℝ) ≤ Real.log (K₀ : ℝ) := by
    have h5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.prop_fld_470
    exact Real.log_le_log (by linarith) (by exact_mod_cast R.prop_fld_1034)
  have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have h_lt_hyp_1782 : 0 ≤ R.coreArithmeticDef_826 := div_nonneg hη.le (Nat.cast_nonneg _)
  have h_step_hyp_23306 : R.coreArithmeticDef_826 ≤ ArtinGaloisNs846.η * (ArtinGaloisNs846.x ^ 6)⁻¹ := by
    have h := R.prop_fld_44
    rw [Real.rpow_neg hx0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hn : (ArtinGaloisNs846.sc.n : ℝ) ≤ ArtinGaloisNs846.x + 1 := by
    rw [hs.n_eq]
    exact (Nat.ceil_lt_add_one hx0.le).le
  have h_le_hyp_7728 : (ArtinGaloisNs846.K : ℝ) * ArtinGaloisNs846.η = Real.log ArtinGaloisNs846.x := ArtinGaloisNs846.matrix_linear_eq_lem_10742
  have h_le_hyp_12562 : ArtinGaloisNs846.η ≤ 1 / 50 := ArtinGaloisNs846.prop_fld_1322
  have h_le_hyp_4202 : 0 < ArtinGaloisNs846.x ^ 6 := by positivity
  have diff_on_diff_exists_lem_8 : Real.log ArtinGaloisNs846.x + 1 ≤ ArtinGaloisNs846.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h3 : (ArtinGaloisNs846.sc.n : ℝ) * R.coreArithmeticDef_826 * (((ArtinGaloisNs846.K + 2 : ℕ) : ℝ) + 4) ≤ 1 := by
    push_cast
    have h_le_hyp_4506 : 0 ≤ (ArtinGaloisNs846.K : ℝ) + 2 + 4 := by positivity
    have submodule_le_lem_172 : (ArtinGaloisNs846.sc.n : ℝ) * R.coreArithmeticDef_826 ≤ (ArtinGaloisNs846.x + 1) * (ArtinGaloisNs846.η * (ArtinGaloisNs846.x ^ 6)⁻¹) :=
      mul_le_mul hn h_step_hyp_23306 h_lt_hyp_1782 (by linarith)
    calc (ArtinGaloisNs846.sc.n : ℝ) * R.coreArithmeticDef_826 * ((ArtinGaloisNs846.K : ℝ) + 2 + 4)
        ≤ (ArtinGaloisNs846.x + 1) * (ArtinGaloisNs846.η * (ArtinGaloisNs846.x ^ 6)⁻¹) * ((ArtinGaloisNs846.K : ℝ) + 2 + 4) :=
          mul_le_mul_of_nonneg_right submodule_le_lem_172 h_le_hyp_4506
      _ = (ArtinGaloisNs846.x + 1) * ((ArtinGaloisNs846.K : ℝ) * ArtinGaloisNs846.η + 6 * ArtinGaloisNs846.η) * (ArtinGaloisNs846.x ^ 6)⁻¹ := by ring
      _ ≤ (ArtinGaloisNs846.x + 1) * ArtinGaloisNs846.x * (ArtinGaloisNs846.x ^ 6)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 h_le_hyp_4202.le)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [h_le_hyp_7728]
          linarith
      _ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact (div_le_one h_le_hyp_4202).2 (artin_galois_le_lem_2980 hx2)
  have h4 : 3 * |B| * Real.log ArtinGaloisNs846.x + Real.log K₀ + 1 ≤ Real.log ArtinGaloisNs846.x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : (0 : ℝ) ≤ Real.log ArtinGaloisNs846.x),
      mul_nonneg (sub_nonneg.2 val_fld_1682) (by linarith : (0 : ℝ) ≤ Real.log K₀ + 1)]
  nlinarith

end ArtinDedekindLSeries.ArtinGaloisNs1402
