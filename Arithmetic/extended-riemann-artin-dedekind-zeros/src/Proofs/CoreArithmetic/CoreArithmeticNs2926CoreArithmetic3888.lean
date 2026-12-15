module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.BaseCoreArithmetic3920
public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.CoreArithmetic.CoreArithmeticNs3496CoreArithmeticLePart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodEqBij
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs720ZmodEq264
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrime
public import Proofs.CoreArithmetic.CoreArithmeticNs2154Log34
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs556CoreArithmeticLe


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs102.CoreArithmeticNs2926

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

theorem core_arithmetic_prop_lem_3888 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ),
    CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R →
    ∀ (W : ℕ) [NeZero W], (16 / ε) ^ m * sc.T ^ c ≤ W → W ≤ N →
    ∃ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc W ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η), ∀ α, AbsZmodStruct2 (ζ α) := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_10 hH
  refine ⟨mvpoly_poly_coeff_le_lem_92, fun ce hce => ⟨max mvpoly_poly_coeff_le_lem_92 2, fun C c hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R hS W _ hW h_le_hyp_8788
  have h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ c := le_trans (le_max_left _ _) hc
  have norm_le_lem_26 : 2 ≤ c := le_trans (le_max_right _ _) hc
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_3790 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 norm_le_lem_26).trans hS.prop_fld_1952
  have prop_fld_1586 : Θ ≤ sc.T / 4 := by nlinarith
  have val_fld_1524 : (4 : ℝ) ≤ sc.T := by nlinarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hε0 : 0 < ε := hS.ε_pos
  obtain ⟨-, -, h_step_hyp_55652, -⟩ := hS.wide
  have h_le_hyp_2972 : (1 : ℝ) ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_mem_hyp_3552 : (1 : ℝ) ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T :=
    one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have he : sc.e ≤ (sc.T ^ mvpoly_poly_coeff_le_lem_92)⁻¹ := by
    rw [hS.prime_val_lt_lem_2.polynomial_rings_iff_lem_178]
    exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 hce)
  have hG : ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420).β * sc.T) ^ mvpoly_poly_coeff_le_lem_92 ≤ sc.G :=
    (pow_le_pow_right₀ h_mem_hyp_3552 h_eq_zero_hyp_128).trans hS.prop_fld_1720
  have h_le_hyp_3324 : (1 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε0]; linarith [hS.card_le_lem_534]
  have core_arithmetic_le_lem_1142 : ⌊4 / ε⌋₊ ≠ 0 := (Nat.floor_pos.2 h_le_hyp_3324).ne'
  obtain ⟨q₀, hq₀, h_step_hyp_1458, h_step_hyp_22926⟩ := Nat.exists_prime_lt_and_le_two_mul _ core_arithmetic_le_lem_1142
  have h_le_hyp_104 : 4 / ε ≤ q₀ := by
    have h1 := Nat.lt_floor_add_one (4 / ε)
    have h2 : ((⌊4 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast h_step_hyp_1458
    linarith
  have h_le_hyp_13402 : (q₀ : ℝ) ≤ 8 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * (⌊4 / ε⌋₊ : ℝ) := by exact_mod_cast h_step_hyp_22926
    have h2 : (⌊4 / ε⌋₊ : ℝ) ≤ 4 / ε := Nat.floor_le (by linarith)
    have h3 : 8 / ε = 2 * (4 / ε) := by ring
    linarith
  have h_dvd_hyp_98 : 8 / ε ≤ 8 * Θ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.prop_fld_2344 (by norm_num)
  have h_le_hyp_8128 : Θ ≤ sc.T / 100 := by nlinarith
  have h_le_hyp_7478 : (q₀ : ℝ) ≤ sc.T := by linarith
  have h_norm_lt_hyp_22 : (q₀ : ℝ) ≤ 16 / ε :=
    h_le_hyp_13402.trans ((div_le_div_iff_of_pos_right hε0).2 (by norm_num))
  have matrix_linear_eq_lem_5150 : Real.exp (((kl + val_fld_1420 : ℕ) : ℝ) * η) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) := by
    have h1 := CoreArithmeticNs2154.exp_le_of_log_lem_20 hS.hη hS.val_fld_128 hε0 hS.card_le_lem_534 hS.log_eq_fld_2 hS.core_arithmetic_ne_lem_212
    have h2 : (3 : ℝ) / 4 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) val_fld_1524
      linarith
    have h3 : 3 / ε = 4 / ε * (3 / 4) := by ring
    have h4 : 4 / ε * (3 / 4) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
      mul_le_mul h_le_hyp_104 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hqW : (q₀ : ℝ) ^ m * sc.T ^ mvpoly_poly_coeff_le_lem_92 ≤ W := by
    have h1 : (q₀ : ℝ) ^ m ≤ (16 / ε) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_norm_lt_hyp_22 m
    have h2 : sc.T ^ mvpoly_poly_coeff_le_lem_92 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 h_eq_zero_hyp_128
    calc (q₀ : ℝ) ^ m * sc.T ^ mvpoly_poly_coeff_le_lem_92 ≤ (16 / ε) ^ m * sc.T ^ c :=
          mul_le_mul h1 h2 (pow_pos val_fld_2864 _).le (pow_pos (div_pos (by norm_num) hε0) _).le
      _ ≤ W := hW
  have h_le_hyp_15380 : Real.log W ≤ sc.T / 4 := by
    have val_fld_3716 : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne W)
    have h1 : Real.log W ≤ Real.log N := Real.log_le_log (by linarith) (by exact_mod_cast h_le_hyp_8788)
    linarith [hS.exp_le_lem_612]
  have key : ∀ α : MatrixLinearNs1586 κ m, ∃ ζ : ZmodLogZmodStruct w sc W ((primePrimeDef_36 m η (-(kl : ℤ)) α.2).convex_measure_eq_lem_2594 h η), AbsZmodStruct2 ζ := by
    intro α
    obtain ⟨hon, hst, hle, -⟩ :=
      CoreArithmeticNs2154.core_arithmetic_le_of_log_lem_22 hS.hh hS.hη hS.val_fld_128 hε0 hS.card_le_lem_534 hS.m_pos hS.log_eq_fld_2 hS.core_arithmetic_ne_lem_212 (α.2 : ℕ)
    refine hC w sc (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 kl val_fld_1420) ⟨⟨he, hS.prop_fld_1062⟩, AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_prop_lem_716 hS.wide h_eq_zero_hyp_128⟩ hG
      q₀ hq₀ h_le_hyp_7478 0 (kl + val_fld_1420) (zero_add _).le matrix_linear_eq_lem_5150 _ m hS.combinatorics_graph_le_lem_680 hst hle hon ?_ W hqW h_le_hyp_15380
    intro j μ coeff_ne_zero_of_val_lem
    by_contra hno
    apply coeff_ne_zero_of_val_lem
    refine hon.2 j μ fun i hi hμ => hno ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, ?_⟩, hμ⟩
    rw [zero_add]; exact hi
  choose ζ hζ using key
  exact ⟨ζ, hζ⟩

end ArtinDedekindLSeries.Base.CoreArithmeticNs102.CoreArithmeticNs2926
