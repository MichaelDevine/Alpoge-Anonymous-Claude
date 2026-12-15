module

public import Proofs.ArtinGalois.ArtinGaloisNs1672ArtinGaloisEq
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1672

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}
  (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)

theorem log_card_le_lem_146 {X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q} {artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'}
    (h : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172) (hQq : ((Q : ℝ) ^ R.r') ≤ ArtinGaloisNs846.q) :
    norm_integral_eq_of_measurable_lem (R.MatrixLinearNs1124 X artinGaloisDef_1172) ^ 2 ≤ ((ArtinGaloisNs846.I : ℝ) + Fintype.card R.ArtinGaloisNs1844) * Fintype.card ArtinGaloisNs846.w.D * Real.log ArtinGaloisNs846.q := by
  have := ArtinGaloisNs846.val_fld_724
  have hQ : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.prime_fld.ne_zero⟩
  have hL := R.artin_galois_eq_lem_1350 h
  rw [show R.MatrixLinearNs1124 X artinGaloisDef_1172 = IsMvpolyPolyIdealEqZeroPred12 ArtinGaloisNs846.w.W _ from rfl, convex_measure_eq_lem_5852 hL]
  refine le_trans (AnalyticZeroFree.log_card_sum_le_lem_20 hL) ?_
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ArtinGaloisNs846.q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_hyp_9322 : (0 : ℝ) < (Q : ℝ) ^ R.r' := pow_pos (by exact_mod_cast R.prime_fld.pos) _
  have hlq : 0 ≤ Real.log ArtinGaloisNs846.q := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_le_hyp_7830 : Real.log ((Q : ℝ) ^ R.r') ≤ Real.log ArtinGaloisNs846.q := Real.log_le_log h_step_hyp_9322 hQq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Real.log_pow] at h_le_hyp_7830 ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ArtinGaloisNs846.w.D), Nat.cast_nonneg (α := ℝ) ArtinGaloisNs846.I,
    Nat.cast_nonneg (α := ℝ) (Fintype.card R.ArtinGaloisNs1844),
    mul_le_mul_of_nonneg_left h_le_hyp_7830 (mul_nonneg (Nat.cast_nonneg (α := ℝ) ArtinGaloisNs846.I) (Nat.cast_nonneg (α := ℝ) (Fintype.card ArtinGaloisNs846.w.D)))]

theorem tensor_liouville_eq_lem_548 {k : ℝ} (hk : 0 ≤ k) (hx : 1 ≤ ArtinGaloisNs846.x) (hq : (R.q₀ : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ k) :
    (R.poly_coeff_mem_of_mvpoly_lem : ℝ) ≤ 2 * k * ArtinGaloisNs846.x + 4 := by
  have hη : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) ArtinGaloisNs846.prop_fld_2004
  have core_arithmetic_eq_zero_lem_46 : 0 < R.coreArithmeticDef_826 := div_pos hη (by exact_mod_cast R.val_fld_2190)
  have hf1 : R.coreArithmeticDef_826 ≤ 1 / 50 := by
    have core_arithmetic_eq_lem_23628 : ArtinGaloisNs846.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have := R.prop_fld_44
    have : ArtinGaloisNs846.η * ArtinGaloisNs846.x ^ (-6 : ℝ) ≤ ArtinGaloisNs846.η := mul_le_of_le_one_right hη.le core_arithmetic_eq_lem_23628
    show ArtinGaloisNs846.η / R.M₀ ≤ 1 / 50
    linarith [ArtinGaloisNs846.prop_fld_1322]
  have hW : 1 / 2 ≤ R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826 := by
    have h1 : Real.log 2 / R.coreArithmeticDef_826 - 1 < logDef_52 R.coreArithmeticDef_826 := Nat.sub_one_lt_floor _
    have h2 : R.coreArithmeticDef_826 * (Real.log 2 / R.coreArithmeticDef_826 - 1) = Real.log 2 - R.coreArithmeticDef_826 := by field_simp
    have h3 := Real.log_two_gt_d9
    nlinarith
  have polynomial_rings_eq_lem_1442 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have h_coeff_eq_hyp_48 : 0 ≤ R.schemeSchemeDef_22 := Real.log_nonneg polynomial_rings_eq_lem_1442
  have h_le_hyp_6204 : R.schemeSchemeDef_22 ≤ 1 + k * ArtinGaloisNs846.x := by
    have hxk : 0 < ArtinGaloisNs846.x ^ k := Real.rpow_pos_of_pos (by linarith) _
    have h1 : R.schemeSchemeDef_22 ≤ Real.log (2 * ArtinGaloisNs846.x ^ k) := Real.log_le_log (by linarith) hq
    rw [Real.log_mul (by norm_num) hxk.ne', Real.log_rpow (by linarith)] at h1
    have h2 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hy : R.schemeSchemeDef_22 / (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826) ≤ 2 * R.schemeSchemeDef_22 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hc := Nat.ceil_lt_add_one (show 0 ≤ R.schemeSchemeDef_22 / (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826) from div_nonneg h_coeff_eq_hyp_48 (by linarith))
  show ((⌈R.schemeSchemeDef_22 / (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826)⌉₊ + 1 : ℕ) : ℝ) ≤ _
  push_cast
  linarith

theorem artin_galois_le_lem_1234 : (ArtinGaloisNs846.N : ℝ) ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin ArtinGaloisNs846.N)))
    (t := (Finset.univ : Finset (Fin ArtinGaloisNs846.I))) (f := ArtinGaloisNs846.core_arithmetic_eq_lem_17920) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  push_cast
  calc (∑ b : Fin ArtinGaloisNs846.I, ((Finset.univ.filter fun ν => ArtinGaloisNs846.core_arithmetic_eq_lem_17920 ν = b).card : ℝ)) ≤ ∑ _b : Fin ArtinGaloisNs846.I, ArtinGaloisNs846.x :=
        Finset.sum_le_sum fun b _ => ArtinGaloisNs846.card_le_fld_10 b
    _ = ArtinGaloisNs846.I * ArtinGaloisNs846.x := by simp

end ArtinDedekindLSeries.ArtinGaloisNs1672
