module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois1082
public import Proofs.ArtinGalois.ArtinGaloisNs1672LogCardLePart2
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart5

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1772

theorem artin_galois_prop_lem_420 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
    ∃ z : ArtinGaloisNs846.w.W.M.F, ArtinGaloisNs846.w.IsRat z (R.Z ^ 2) (ArtinGaloisNs846.I * ArtinGaloisNs846.h / 4) ∧ dist z (artinGaloisDef_1562 R X) ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs2736.artin_galois_prop_lem_1082 hH β₀ A a K₀ Q cH
  refine ⟨c₁, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max x₁ (max 1 (40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5))),
    fun ArtinGaloisNs846 R hx X artinGaloisDef_1172 h_ideal_le_hyp_2 => ?_⟩
  haveI := ArtinGaloisNs846.val_fld_724
  have hcol := hx₁ ArtinGaloisNs846 R (le_trans (le_max_left _ _) hx) X artinGaloisDef_1172 h_ideal_le_hyp_2
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : 40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5) ≤ ArtinGaloisNs846.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have ha := R.prop_fld_306
  have core_arithmetic_exists_lem_758 : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by positivity
  rw [abs_of_nonneg core_arithmetic_exists_lem_758] at hxK
  set k : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hk
  set K : ℝ := 2 * k + 5 with hK
  have hK0 : 0 < K := by positivity
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hpc : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) ≤ 2 * k * ArtinGaloisNs846.x + 4 := R.tensor_liouville_eq_lem_548 core_arithmetic_exists_lem_758 hx1 R.prop_fld_2394
  have hI1 : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have h_le_hyp_10774 : (1 : ℝ) ≤ ArtinGaloisNs846.x ^ a := Real.one_le_rpow hx1 ha
  have hxa : ArtinGaloisNs846.x ^ (a + 1) = ArtinGaloisNs846.x ^ a * ArtinGaloisNs846.x := Real.rpow_add_one hx0.ne' a
  have hN : ((ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem + 1 : ℕ) : ℝ) ≤ K * ArtinGaloisNs846.x ^ (a + 1) := by
    push_cast
    rw [hxa]
    have hp : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) ≤ (2 * k + 4) * ArtinGaloisNs846.x := by nlinarith
    have h1 := mul_le_mul ArtinGaloisNs846.matrix_linear_mem_lem_1192 hp (Nat.cast_nonneg _) (by positivity)
    have h2 : 1 ≤ ArtinGaloisNs846.x ^ a * ArtinGaloisNs846.x := one_le_mul_of_one_le_of_one_le h_le_hyp_10774 hx1
    nlinarith [h1, h2]
  have hN1 : (1 : ℝ) ≤ ((ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hR1 : (1 : ℝ) ≤ ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1)) := Real.one_le_rpow hx1 (by positivity)
  have h_step_hyp_59316 : ArtinGaloisNs846.x ^ (4 * (a + 30) + k) ≤ R.Z := by
    have polynomial_rings_eq_lem_1442 : ArtinGaloisNs846.x ^ k ≤ (R.q₀ : ℝ) := R.prop_fld_724
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ R.q₀ := le_trans (Real.one_le_rpow hx1 core_arithmetic_exists_lem_758) polynomial_rings_eq_lem_1442
    have hg : 10 * Fintype.card (L ≃ₐ[ℚ] L) ≠ 0 := by positivity
    have h_step_hyp_62604 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ polynomial_rings_eq_lem_774 hg
    calc ArtinGaloisNs846.x ^ (4 * (a + 30) + k) = ArtinGaloisNs846.x ^ (4 * (a + 30)) * ArtinGaloisNs846.x ^ k := Real.rpow_add hx0 _ _
      _ ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
          gcongr
          exact polynomial_rings_eq_lem_1442.trans h_step_hyp_62604
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.card_le_fld_14
  have hS : ((ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem + 1 : ℕ) : ℝ) * (ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1)) + 2) ≤
      3 * K * ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
    rw [Real.rpow_add hx0]
    have h3 : ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1)) + 2 ≤ 3 * ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1)) := by linarith
    calc ((ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem + 1 : ℕ) : ℝ) * (ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1)) + 2)
        ≤ (K * ArtinGaloisNs846.x ^ (a + 1)) * (3 * ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1))) :=
          mul_le_mul hN h3 (by positivity) (by positivity)
      _ = 3 * K * (ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1)) * ArtinGaloisNs846.x ^ (a + 1)) := by ring
  have val_fld_2826 : (a + 12) * (cH + 1) + (a + 1) + 1 ≤ 4 * (a + 30) + k := by
    rw [hk]
    nlinarith
  have h_step_hyp_6958 : 2 * (((ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem + 1 : ℕ) : ℝ) * (ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1)) + 2)) ≤ R.Z := by
    calc 2 * (((ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem + 1 : ℕ) : ℝ) * (ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1)) + 2))
        ≤ 6 * K * ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by linarith
      _ ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
          gcongr
          linarith
      _ = ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1) + (a + 1) + 1) := by
          rw [Real.rpow_add_one hx0.ne']
          ring
      _ ≤ ArtinGaloisNs846.x ^ (4 * (a + 30) + k) := Real.rpow_le_rpow_of_exponent_le hx1 val_fld_2826
      _ ≤ R.Z := h_step_hyp_59316
  have h_le_hyp_9648 : (100 : ℝ) ≤ R.Z := R.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ R.Z := by linarith
  set N' : ℝ := ((ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem + 1 : ℕ) : ℝ) with hN'
  set R₁ : ℝ := ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1)) with hR₁
  set S : ℝ := N' * (R₁ + 2) with h_step_hyp_43226
  set B₁ : ℝ := ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ (-(10 * a + 70)) with hB₁
  set e₀ : ℝ := ArtinGaloisNs846.x ^ (-(2 * a + 20)) with he₀
  have h_le_hyp_4744 : R.Z ^ 100 ≤ ArtinGaloisNs846.h :=
    le_trans (pow_le_pow_right₀ val_fld_588 (by omega : 100 ≤ 10 * (convexMeasureDef_830 + primitiveElementConstant) + 100)) R.prop_fld_1728
  have infPlaceFinPlaceDiscrDef : 0 ≤ ArtinGaloisNs846.h := le_trans (pow_nonneg (by linarith) _) h_le_hyp_4744
  have h_le_hyp_14702 : 16 * R.Z ^ 4 ≤ ArtinGaloisNs846.h := by
    have h_step_hyp_50644 : (16 : ℝ) ≤ R.Z ^ 96 := le_trans (by linarith) (le_self_pow₀ val_fld_588 (by norm_num))
    have : 16 * R.Z ^ 4 ≤ R.Z ^ 100 := by
      calc 16 * R.Z ^ 4 ≤ R.Z ^ 96 * R.Z ^ 4 := mul_le_mul_of_nonneg_right h_step_hyp_50644 (by positivity)
        _ = R.Z ^ 100 := by ring
    linarith
  have val_fld_4070 : 0 ≤ N' := by linarith
  have hS0 : 0 < S := by positivity
  have h_le_hyp_12420 : N' ≤ S := le_mul_of_one_le_right val_fld_4070 (by linarith)
  have h_le_hyp_5150 : S ≤ R.Z := by linarith
  have h_ne_hyp_148 : (1 : ℝ) ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 := le_trans (by norm_num) ArtinGaloisNs846.w.val_fld_6436.hundred
  have h_le_hyp_3178 : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ R.Z := le_trans (le_self_pow₀ h_ne_hyp_148 (by norm_num)) R.artin_galois_le_lem_1856
  have hxe : ArtinGaloisNs846.x ^ (2 * a + 20) ≤ R.Z :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) h_step_hyp_59316
  have diff_on_diff_exists_lem_8 : Real.log (2 * S / e₀) ≤ 2 * R.Z := by
    have log_height_le_lem_26 : 2 * S / e₀ = 2 * S * ArtinGaloisNs846.x ^ (2 * a + 20) := by
      rw [he₀, Real.rpow_neg hx0.le, div_inv_eq_mul]
    rw [log_height_le_lem_26]
    have hpos : 0 < 2 * S * ArtinGaloisNs846.x ^ (2 * a + 20) := by positivity
    calc Real.log (2 * S * ArtinGaloisNs846.x ^ (2 * a + 20)) ≤ Real.log (R.Z * R.Z) :=
          Real.log_le_log hpos (mul_le_mul h_step_hyp_6958 hxe (by positivity) (by linarith))
      _ = Real.log R.Z + Real.log R.Z := Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * R.Z := by
          have := Real.log_le_sub_one_of_pos (show 0 < R.Z by linarith)
          linarith
  have h_le_hyp_6342 : ArtinGaloisNs846.w.artinGaloisDef_1328 * N' * S * Real.log (2 * S / e₀) ≤ 2 * R.Z ^ 4 := by
    have h_le_hyp_3126 : 0 ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 * N' * S := mul_nonneg (mul_nonneg (by linarith) val_fld_4070) hS0.le
    have h_le_hyp_12700 : ArtinGaloisNs846.w.artinGaloisDef_1328 * N' * S ≤ R.Z * R.Z * R.Z :=
      mul_le_mul (mul_le_mul h_le_hyp_3178 (h_le_hyp_12420.trans h_le_hyp_5150) val_fld_4070 (by linarith)) h_le_hyp_5150 hS0.le (by positivity)
    calc ArtinGaloisNs846.w.artinGaloisDef_1328 * N' * S * Real.log (2 * S / e₀) ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 * N' * S * (2 * R.Z) :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h_le_hyp_3126
      _ ≤ R.Z * R.Z * R.Z * (2 * R.Z) := mul_le_mul_of_nonneg_right h_le_hyp_12700 (by linarith)
      _ = 2 * R.Z ^ 4 := by ring
  have hNB : N' * B₁ ≤ ArtinGaloisNs846.h / 8 := by
    have hxm : ArtinGaloisNs846.x ^ (a + 1) * ArtinGaloisNs846.x ^ (-(10 * a + 70)) ≤ ArtinGaloisNs846.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hKx : K * ArtinGaloisNs846.x⁻¹ ≤ 1 / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]
      linarith
    calc N' * B₁ ≤ (K * ArtinGaloisNs846.x ^ (a + 1)) * (ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ (-(10 * a + 70))) :=
          mul_le_mul_of_nonneg_right hN (mul_nonneg infPlaceFinPlaceDiscrDef (Real.rpow_nonneg hx0.le _))
      _ = ArtinGaloisNs846.h * (K * (ArtinGaloisNs846.x ^ (a + 1) * ArtinGaloisNs846.x ^ (-(10 * a + 70)))) := by ring
      _ ≤ ArtinGaloisNs846.h * (K * ArtinGaloisNs846.x⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxm hK0.le) infPlaceFinPlaceDiscrDef
      _ ≤ ArtinGaloisNs846.h * (1 / 8) := mul_le_mul_of_nonneg_left hKx infPlaceFinPlaceDiscrDef
      _ = ArtinGaloisNs846.h / 8 := by ring
  have hH : N' * B₁ + ArtinGaloisNs846.w.artinGaloisDef_1328 * N' * S * Real.log (2 * S / e₀) ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.h / 4 := by
    have : ArtinGaloisNs846.h / 4 ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.h / 4 := by nlinarith
    linarith
  have he0 : 0 < e₀ := Real.rpow_pos_of_pos hx0 _
  have h_eq_hyp_7504 : e₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have h_sum_hyp_8 : 20 * N' * e₀ ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) := by
    have h_le_hyp_4604 : ArtinGaloisNs846.x ^ (a + 1) * ArtinGaloisNs846.x ^ (-(2 * a + 20)) ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) * ArtinGaloisNs846.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h_le_hyp_11598 : 20 * K * ArtinGaloisNs846.x⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hx0]
      linarith
    have hx12 : 0 ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
    calc 20 * N' * e₀ ≤ 20 * (K * ArtinGaloisNs846.x ^ (a + 1)) * ArtinGaloisNs846.x ^ (-(2 * a + 20)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) he0.le
      _ = 20 * K * (ArtinGaloisNs846.x ^ (a + 1) * ArtinGaloisNs846.x ^ (-(2 * a + 20))) := by ring
      _ ≤ 20 * K * (ArtinGaloisNs846.x ^ (-12 : ℝ) * ArtinGaloisNs846.x⁻¹) := mul_le_mul_of_nonneg_left h_le_hyp_4604 (by positivity)
      _ = ArtinGaloisNs846.x ^ (-12 : ℝ) * (20 * K * ArtinGaloisNs846.x⁻¹) := by ring
      _ ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) * 1 := mul_le_mul_of_nonneg_left h_le_hyp_11598 hx12
      _ = ArtinGaloisNs846.x ^ (-12 : ℝ) := mul_one _
  have h_step_hyp_49952 : ∀ V : ℝ, ∃ e₁ : ℝ, 0 < e₁ ∧ V / e₁ ^ 3 ≤ ArtinGaloisNs846.sc.ω.Λ := by
    intro V
    have hΛ := ArtinGaloisNs846.sc.ω.val_fld_550
    refine ⟨max 1 (|V| / ArtinGaloisNs846.sc.ω.Λ), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    have he1 : (1 : ℝ) ≤ max 1 (|V| / ArtinGaloisNs846.sc.ω.Λ) := le_max_left _ _
    have h_eq_hyp_1590 : max 1 (|V| / ArtinGaloisNs846.sc.ω.Λ) ≤ max 1 (|V| / ArtinGaloisNs846.sc.ω.Λ) ^ 3 := le_self_pow₀ he1 (by norm_num)
    have h_diff_on_diff_hyp_40 : |V| ≤ ArtinGaloisNs846.sc.ω.Λ * max 1 (|V| / ArtinGaloisNs846.sc.ω.Λ) := by
      have := le_max_right 1 (|V| / ArtinGaloisNs846.sc.ω.Λ)
      rw [div_le_iff₀ hΛ] at this
      linarith
    rw [div_le_iff₀ (pow_pos (by linarith) 3)]
    have := mul_le_mul_of_nonneg_left h_eq_hyp_1590 hΛ.le
    linarith [le_abs_self V]
  obtain ⟨e₁, he₁, hΛ⟩ := h_step_hyp_49952 ((Fintype.card ArtinGaloisNs846.w.D : ℝ) *
    (8 * S * N' ^ 3 * (N' * B₁ + ArtinGaloisNs846.w.artinGaloisDef_1328 * N' * S * Real.log (2 * S / e₀))))
  obtain ⟨⟨z, hz, h_norm_lt_hyp_44⟩, -⟩ := ArtinGaloisNs846.w.convex_measure_eq_of_log_card_lem_10 (Finset.univ : Finset (Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem))
    (N := ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem + 1) (by simp) (Nat.le_add_left 1 _)
    (fun bi => R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inr bi))) ArtinGaloisNs846.q (X (.inr bi))) (fun _ => 1) ArtinGaloisNs846.sc.ω
    ArtinGaloisNs846.prime_val_lt_lem_2.val_fld_2066.2.1 (R₀ := R₁) (B₀ := B₁) (e₀ := e₀) (e₁ := e₁) (S := S)
    (fun i _ => (hcol i).1) (fun i _ => (hcol i).2) (fun _ _ => le_rfl) hR1
    (mul_nonneg infPlaceFinPlaceDiscrDef (Real.rpow_nonneg hx0.le _)) he0 h_eq_hyp_7504 he₁ h_step_hyp_43226 hΛ
  refine ⟨z, ⟨hz.fin, hz.mean, hz.range.mono (h_step_hyp_6958.trans (le_self_pow₀ val_fld_588 (by norm_num))), hz.ht.trans hH⟩, ?_⟩
  have hy : artinGaloisDef_1562 R X = core_arithmetic_prop_lem_1546 Finset.univ fun bi : Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem =>
      (1 : ℝ≥0) • R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inr bi))) ArtinGaloisNs846.q (X (.inr bi)) := by
    simp only [one_smul]
    rfl
  rw [hy]
  exact h_norm_lt_hyp_44.trans h_sum_hyp_8

end ArtinGaloisNs1772

end ArtinDedekindLSeries

end
