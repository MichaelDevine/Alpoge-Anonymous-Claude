module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1772.ArtinGaloisNs2010

theorem exp_iff_lem_6 {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-y) < a₀ * Real.exp (-x) ↔ x < y := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_lt.mp hc
    have : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left this ha.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) ha

theorem exp_iff_lem_16 {a₀ x y : ℝ} (ha : 0 < a₀) : a₀ * Real.exp (-x) ≤ a₀ * Real.exp (-y) ↔ y ≤ x := by
  constructor
  · intro h
    by_contra hc
    have hc' := not_le.mp hc
    have : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    have := mul_lt_mul_of_pos_left this ha
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha.le

theorem exp_iff_lem_10 {a₀ η x : ℝ} (ha : 0 < a₀) (M : ℝ) (t : ℕ) :
    a₀ * Real.exp (-x) ∈ Set.Ioc (a₀ * Real.exp (-(M * η)) * Real.exp (t * η))
      (a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η)) ↔
      (M - t - 1) * η ≤ x ∧ x < (M - t) * η := by
  have e1 : a₀ * Real.exp (-(M * η)) * Real.exp (t * η) = a₀ * Real.exp (-((M - t) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : a₀ * Real.exp (-(M * η)) * Real.exp ((t + 1) * η) = a₀ * Real.exp (-((M - t - 1) * η)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [Set.mem_Ioc, e1, e2, exp_iff_lem_6 ha, exp_iff_lem_16 ha]
  exact and_comm

theorem log_exp_iff_lem_2 {a₀ η μ : ℝ} (ha : 0 < a₀) (hη : 0 < η) (hμ : 0 < μ) (M : ℤ) (t : ℕ) :
    μ ∈ Set.Ioc (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp (t * η))
        (a₀ * Real.exp (-((M : ℝ) * η)) * Real.exp ((t + 1) * η)) ↔
      ⌊Real.log (a₀ / μ) / η⌋ = M - t - 1 := by
  have h_exp_le_hyp_42 : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
    have := ha.ne'
    rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
    field_simp
  have h := exp_iff_lem_10 (x := Real.log (a₀ / μ)) (η := η) ha (M : ℝ) t
  rw [h_exp_le_hyp_42] at h
  rw [h, Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem artin_galois_le_lem_148 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (b : Fin ArtinGaloisNs846.I)
    (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ ArtinGaloisNs846.CoreArithmeticNs2796 b τ u := by
  unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold coreArithmeticDef_2130
  split_ifs <;> positivity

theorem exp_le_lem_196 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ bi : Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem, ∃ g : CoreArithmeticNs2422, ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3 ≤ g.β ∧ g.β ≤ ArtinGaloisNs846.a₀ / R.q₀ ∧
      (g.K : ℝ) ≤ ArtinGaloisNs846.x ^ (a + 12) ∧ Real.exp (g.K * g.η) ≤ 2 ∧
      ConvexMeasureNs884.ArtinGaloisNs2186 g ArtinGaloisNs846.sc.n (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inr bi))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max x₁ 8, fun ArtinGaloisNs846 R hx bi => ?_⟩
  have h_le_hyp_6580 : (8 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, h_step_hyp_36928, -⟩ := hx₁ ArtinGaloisNs846 R (le_trans (le_max_left _ _) hx)
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  have hT : (100 : ℝ) ≤ ArtinGaloisNs846.sc.T := ArtinGaloisNs846.sc.artin_galois_le_lem_1846
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (by positivity) ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1688
  have ha₀ : 0 < ArtinGaloisNs846.a₀ := by unfold ArtinGaloisNs692.a₀; positivity
  have h_lt_hyp_1032 : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.val_fld_2190
  have core_arithmetic_eq_zero_lem_46 : 0 < R.coreArithmeticDef_826 := by unfold ArtinGaloisNs1672.coreArithmeticDef_826; positivity
  have h_le_hyp_6114 : R.coreArithmeticDef_826 ≤ 1 / 50 := by
    unfold ArtinGaloisNs1672.coreArithmeticDef_826
    exact (div_le_self h_lt_hyp_1032.le hM).trans ArtinGaloisNs846.prop_fld_1322
  have h_le_hyp_7420 : R.coreArithmeticDef_826 ≤ 1 / 10 := by linarith
  obtain ⟨h_prod_ne_zero_hyp_6, h_lt_hyp_1136⟩ := log_le_lem_882 core_arithmetic_eq_zero_lem_46 h_le_hyp_7420
  have h_le_hyp_708 : (0 : ℝ) < logDef_52 R.coreArithmeticDef_826 := by exact_mod_cast h_prod_ne_zero_hyp_6
  have h_le_hyp_11980 : ArtinGaloisNs846.x ≤ R.q₀ := by
    have h1 : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have ha := R.prop_fld_306
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg cH)
      linarith
    calc ArtinGaloisNs846.x = ArtinGaloisNs846.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ArtinGaloisNs846.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 h1
      _ ≤ R.q₀ := R.prop_fld_724
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < R.q₀ := by linarith
  have hL2 : 2 ≤ R.schemeSchemeDef_22 := by
    unfold ArtinGaloisNs1672.schemeSchemeDef_22
    have h_dvd_hyp_98 : Real.log 8 ≤ Real.log R.q₀ := Real.log_le_log (by norm_num) (by linarith)
    have h_le_hyp_10462 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have h_log_eq_hyp_6 := Real.log_two_lt_d9
  have h_le_hyp_14992 : ((bi.2 : ℕ) : ℝ) + 1 ≤ R.poly_coeff_mem_of_mvpoly_lem := by exact_mod_cast bi.2.isLt
  have hpc : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) * (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826) ≤ R.schemeSchemeDef_22 + 2 * Real.log 2 := by
    have hm : 0 < R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826 := mul_pos core_arithmetic_eq_zero_lem_46 h_le_hyp_708
    have hc := Nat.ceil_lt_add_one (div_nonneg (by linarith : (0 : ℝ) ≤ R.schemeSchemeDef_22) hm.le)
    have h_eq_hyp_6360 : (R.poly_coeff_mem_of_mvpoly_lem : ℝ) = ⌈R.schemeSchemeDef_22 / (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826)⌉₊ + 1 := by
      unfold ArtinGaloisNs1672.poly_coeff_mem_of_mvpoly_lem convexMeasureDef_162
      push_cast
      ring
    rw [h_eq_hyp_6360]
    have h1 : ((⌈R.schemeSchemeDef_22 / (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826)⌉₊ : ℝ) + 1) * (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826) ≤
        (R.schemeSchemeDef_22 / (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826) + 2) * (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826) :=
      mul_le_mul_of_nonneg_right (by linarith) hm.le
    rw [add_mul (R.schemeSchemeDef_22 / (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826)), div_mul_cancel₀ _ hm.ne'] at h1
    linarith
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℤ, M = ⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ + ((bi.2 : ℕ) + 1) * (logDef_52 R.coreArithmeticDef_826 : ℤ) := ⟨_, rfl⟩
  have schemes_curves_mem_lem_272 : R.schemeSchemeDef_22 ≤ (⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ : ℝ) * R.coreArithmeticDef_826 := (div_le_iff₀ core_arithmetic_eq_zero_lem_46).mp (Int.le_ceil _)
  have core_arithmetic_eq_lem_1694 : (⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ : ℝ) * R.coreArithmeticDef_826 < R.schemeSchemeDef_22 + R.coreArithmeticDef_826 := by
    have := Int.ceil_lt_add_one (R.schemeSchemeDef_22 / R.coreArithmeticDef_826)
    have h := mul_lt_mul_of_pos_right this core_arithmetic_eq_zero_lem_46
    rwa [add_mul, div_mul_cancel₀ _ core_arithmetic_eq_zero_lem_46.ne', one_mul] at h
  have h_ne_zero_hyp_806 : (M : ℝ) * R.coreArithmeticDef_826 =
      (⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ : ℝ) * R.coreArithmeticDef_826 + (((bi.2 : ℕ) : ℝ) + 1) * (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826) := by
    rw [h_step_hyp_22732]
    push_cast
    ring
  have hcol : (((bi.2 : ℕ) : ℝ) + 1) * (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826) ≤ R.poly_coeff_mem_of_mvpoly_lem * (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826) :=
    mul_le_mul_of_nonneg_right h_le_hyp_14992 (mul_pos core_arithmetic_eq_zero_lem_46 h_le_hyp_708).le
  have h_le_hyp_146 : 0 ≤ (((bi.2 : ℕ) : ℝ) + 1) * (R.coreArithmeticDef_826 * logDef_52 R.coreArithmeticDef_826) := by positivity
  have val_fld_2826 : R.schemeSchemeDef_22 ≤ (M : ℝ) * R.coreArithmeticDef_826 := by linarith
  have val_fld_1674 : (M : ℝ) * R.coreArithmeticDef_826 ≤ 3 * R.schemeSchemeDef_22 := by linarith
  have h_lt_hyp_2036 : 0 < ArtinGaloisNs846.a₀ * Real.exp (-((M : ℝ) * R.coreArithmeticDef_826)) := mul_pos ha₀ (Real.exp_pos _)
  refine ⟨⟨ArtinGaloisNs846.a₀ * Real.exp (-((M : ℝ) * R.coreArithmeticDef_826)), R.coreArithmeticDef_826, logDef_52 R.coreArithmeticDef_826, h_lt_hyp_2036, core_arithmetic_eq_zero_lem_46, h_le_hyp_6114⟩, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hq3 : (R.q₀ : ℝ) ^ 3 = Real.exp (3 * R.schemeSchemeDef_22) := by
      unfold ArtinGaloisNs1672.schemeSchemeDef_22
      rw [show (3 : ℝ) * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log polynomial_rings_eq_lem_1442]
    show ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3 ≤ ArtinGaloisNs846.a₀ * Real.exp (-((M : ℝ) * R.coreArithmeticDef_826))
    rw [hq3, div_eq_mul_inv, ← Real.exp_neg, exp_iff_lem_16 ha₀]
    exact val_fld_1674
  ·
    have polynomial_rings_eq_lem_774 : (R.q₀ : ℝ) = Real.exp R.schemeSchemeDef_22 := by unfold ArtinGaloisNs1672.schemeSchemeDef_22; rw [Real.exp_log polynomial_rings_eq_lem_1442]
    show ArtinGaloisNs846.a₀ * Real.exp (-((M : ℝ) * R.coreArithmeticDef_826)) ≤ ArtinGaloisNs846.a₀ / R.q₀
    rw [polynomial_rings_eq_lem_774, div_eq_mul_inv, ← Real.exp_neg, exp_iff_lem_16 ha₀]
    exact val_fld_2826
  ·
    show (logDef_52 R.coreArithmeticDef_826 : ℝ) ≤ ArtinGaloisNs846.x ^ (a + 12)
    have val_fld_3716 : (logDef_52 R.coreArithmeticDef_826 : ℝ) ≤ Real.log 2 / R.coreArithmeticDef_826 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg one_le_two) core_arithmetic_eq_zero_lem_46.le)
    have val_fld_2744 : Real.log 2 / R.coreArithmeticDef_826 ≤ 1 / R.coreArithmeticDef_826 := div_le_div_of_nonneg_right (by linarith) core_arithmetic_eq_zero_lem_46.le
    have hxa : (ArtinGaloisNs846.x ^ (a + 7))⁻¹ ≤ R.coreArithmeticDef_826 := by
      have h1 : ArtinGaloisNs846.x ^ (-a) * ArtinGaloisNs846.x ^ (-7 : ℝ) ≤ ArtinGaloisNs846.η * ArtinGaloisNs846.x ^ (-7 : ℝ) :=
        mul_le_mul_of_nonneg_right ArtinGaloisNs846.prop_fld_2004 (by positivity)
      have h2 : ArtinGaloisNs846.x ^ (-a) * ArtinGaloisNs846.x ^ (-7 : ℝ) = (ArtinGaloisNs846.x ^ (a + 7))⁻¹ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
        ring_nf
      have h3 := R.prop_fld_1756
      unfold ArtinGaloisNs1672.coreArithmeticDef_826
      linarith
    have hinv : 1 / R.coreArithmeticDef_826 ≤ ArtinGaloisNs846.x ^ (a + 7) := by
      rw [one_div]
      exact (inv_le_comm₀ (by positivity) core_arithmetic_eq_zero_lem_46).mp hxa
    have hmono : ArtinGaloisNs846.x ^ (a + 7) ≤ ArtinGaloisNs846.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  ·
    show Real.exp ((logDef_52 R.coreArithmeticDef_826 : ℝ) * R.coreArithmeticDef_826) ≤ 2
    calc Real.exp ((logDef_52 R.coreArithmeticDef_826 : ℝ) * R.coreArithmeticDef_826) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  ·
    have h_le_hyp_13786 : ∀ τ u, R.S (.inr bi) τ u ≤ ArtinGaloisNs846.sc.n := by
      intro τ u
      show IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ u ≤ ArtinGaloisNs846.sc.n
      unfold IsConvexMeasureLePred58
      split_ifs
      · exact convex_measure_eq_zero_lem_352 (fun τ u => artin_galois_le_lem_148 ArtinGaloisNs846 bi.1 τ u) τ u
      · exact Nat.cast_nonneg _
    intro τ
    obtain ⟨-, -, g', -, -, h_step_hyp_62040⟩ := h_step_hyp_36928 (.inr bi)
    obtain ⟨⟨hmeas, hbdd, hanti, -⟩, -, -⟩ := h_step_hyp_62040 τ
    refine ⟨⟨hmeas, hbdd, hanti, fun m hm => ?_⟩, ⟨fun d t ht μ hμ μ' hμ' => ?_, fun d μ hoff => ?_⟩, ?_⟩
    ·
      funext μ
      show IsLogLtPred ArtinGaloisNs846.a₀ (R.S (.inr bi) τ) m μ = 0
      unfold IsLogLtPred
      rw [ite_eq_right_iff]
      rintro ⟨-, hlt⟩
      exfalso
      have h1 := h_le_hyp_13786 τ (Real.log (ArtinGaloisNs846.a₀ / μ))
      have h2 : (ArtinGaloisNs846.sc.n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    ·
      have h_lt_hyp_1674 : 0 < μ := lt_trans (mul_pos h_lt_hyp_2036 (Real.exp_pos _)) hμ.1
      have h_lt_hyp_586 : 0 < μ' := lt_trans (mul_pos h_lt_hyp_2036 (Real.exp_pos _)) hμ'.1
      have hc := (log_exp_iff_lem_2 ha₀ core_arithmetic_eq_zero_lem_46 h_lt_hyp_1674 M t).mp hμ
      have hc' := (log_exp_iff_lem_2 ha₀ core_arithmetic_eq_zero_lem_46 h_lt_hyp_586 M t).mp hμ'
      have core_arithmetic_exists_lem_630 := convex_measure_eq_zero_lem_90 (L := R.schemeSchemeDef_22) (n := ArtinGaloisNs846.sc.n) (F := ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) core_arithmetic_eq_zero_lem_46 (bi.2 : ℕ) τ
      have e1 : R.S (.inr bi) τ (Real.log (ArtinGaloisNs846.a₀ / μ)) = R.S (.inr bi) τ (Real.log (ArtinGaloisNs846.a₀ / μ')) := by
        show IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ (Real.log (ArtinGaloisNs846.a₀ / μ)) =
          IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ (Real.log (ArtinGaloisNs846.a₀ / μ'))
        rw [core_arithmetic_exists_lem_630 (Real.log (ArtinGaloisNs846.a₀ / μ)), core_arithmetic_exists_lem_630 (Real.log (ArtinGaloisNs846.a₀ / μ')), hc, hc']
      show IsLogLtPred ArtinGaloisNs846.a₀ (R.S (.inr bi) τ) d μ = IsLogLtPred ArtinGaloisNs846.a₀ (R.S (.inr bi) τ) d μ'
      unfold IsLogLtPred
      rw [e1]
      simp only [h_lt_hyp_1674, h_lt_hyp_586, true_and]
    ·
      show IsLogLtPred ArtinGaloisNs846.a₀ (R.S (.inr bi) τ) d μ = 0
      unfold IsLogLtPred
      rw [ite_eq_right_iff]
      rintro ⟨h_lt_hyp_1674, hlt⟩
      exfalso
      have coeff_ne_zero_of_val_lem : R.S (.inr bi) τ (Real.log (ArtinGaloisNs846.a₀ / μ)) ≠ 0 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        intro h0
        rw [h0] at hlt
        linarith
      have core_arithmetic_prop_lem_2620 : ((⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ : ℝ) + ((bi.2 : ℕ) : ℝ) * logDef_52 R.coreArithmeticDef_826) * R.coreArithmeticDef_826 ≤
            Real.log (ArtinGaloisNs846.a₀ / μ) ∧
          Real.log (ArtinGaloisNs846.a₀ / μ) < ((⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * logDef_52 R.coreArithmeticDef_826) * R.coreArithmeticDef_826 := by
        by_contra hcon
        apply coeff_ne_zero_of_val_lem
        apply convex_measure_eq_zero_lem_402 core_arithmetic_eq_zero_lem_46 h_le_hyp_7420
        rcases not_and_or.mp hcon with h | h
        · exact Or.inl (not_le.mp h)
        · exact Or.inr (not_lt.mp h)
      obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌊Real.log (ArtinGaloisNs846.a₀ / μ) / R.coreArithmeticDef_826⌋ := ⟨_, rfl⟩
      have hN1 : ⌈R.schemeSchemeDef_22 / R.coreArithmeticDef_826⌉ + ((bi.2 : ℕ) : ℤ) * (logDef_52 R.coreArithmeticDef_826 : ℤ) ≤ N := by
        rw [hN, Int.le_floor, le_div_iff₀ core_arithmetic_eq_zero_lem_46]
        push_cast
        exact core_arithmetic_prop_lem_2620.1
      have hN2 : N < M := by
        rw [hN, Int.floor_lt, div_lt_iff₀ core_arithmetic_eq_zero_lem_46, h_step_hyp_22732]
        push_cast
        exact core_arithmetic_prop_lem_2620.2
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = M - 1 - N := ⟨(M - 1 - N).toNat, Int.toNat_of_nonneg (by omega)⟩
      have cardSumDef_10 : t < logDef_52 R.coreArithmeticDef_826 := by
        have : (t : ℤ) < (logDef_52 R.coreArithmeticDef_826 : ℤ) := by rw [ht, h_step_hyp_22732]; linarith
        exact_mod_cast this
      have hmem : μ ∈ Set.Ioc (ArtinGaloisNs846.a₀ * Real.exp (-((M : ℝ) * R.coreArithmeticDef_826)) * Real.exp (t * R.coreArithmeticDef_826))
          (ArtinGaloisNs846.a₀ * Real.exp (-((M : ℝ) * R.coreArithmeticDef_826)) * Real.exp ((t + 1) * R.coreArithmeticDef_826)) := by
        rw [log_exp_iff_lem_2 ha₀ core_arithmetic_eq_zero_lem_46 h_lt_hyp_1674 M t, ← hN]
        omega
      exact hoff t cardSumDef_10 hmem
    ·
      intro k μ
      show IsLogLtPred ArtinGaloisNs846.a₀ (R.S (.inr bi) τ) k μ ≤ 1
      unfold IsLogLtPred
      split_ifs <;> simp

end ArtinGaloisNs1772.ArtinGaloisNs2010

end ArtinDedekindLSeries
