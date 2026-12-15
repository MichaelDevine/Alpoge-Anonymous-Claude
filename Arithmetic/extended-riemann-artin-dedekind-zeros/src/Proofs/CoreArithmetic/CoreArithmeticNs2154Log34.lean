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
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpMem20


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs102.CoreArithmeticNs2154

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.Filter

private theorem log_prop_lem_34 {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) (kl i : ℕ) :
    (ArtinDedekindLSeries.CoreArithmeticNs130.primePrimeDef_36 m η (-(kl : ℤ)) i).ConvexMeasureSitesNs2 m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := by
  have hr0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hE : (0 : ℤ) ≤ ⌈Real.log 2 / η⌉ :=
    Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [ArtinDedekindLSeries.CoreArithmeticNs130.primePrimeDef_36, ArtinDedekindLSeries.CoreArithmeticNs130.artinGaloisDef_26]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [ArtinDedekindLSeries.CoreArithmeticNs130.primePrimeDef_36, ArtinDedekindLSeries.CoreArithmeticNs130.artinGaloisDef_26]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / m := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have h_le_hyp_10940 : (m : ℝ) ≤ j := by exact_mod_cast hj
    have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [ArtinDedekindLSeries.CoreArithmeticNs130.primePrimeDef_36, ArtinDedekindLSeries.CoreArithmeticNs130.artinGaloisDef_26]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [ArtinDedekindLSeries.CoreArithmeticNs130.primePrimeDef_36] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with h1 h2
    all_goals first
      | exact absurd rfl coeff_ne_zero_of_val_lem
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

private theorem core_arithmetic_prop_lem_2298 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (s : ℤ) :
    (P.shift s).ConvexMeasureSitesNs2 m (k₀ + s) (k₁ + s) := by
  refine ⟨fun k => hP.1 (k - s), fun j k => hP.2.1 j (k - s), fun j k hj => hP.2.2.1 j (k - s) hj,
    fun j k coeff_ne_zero_of_val_lem => ?_⟩
  have := hP.2.2.2 j (k - s) coeff_ne_zero_of_val_lem
  constructor <;> omega

private theorem log_lt_lem_6 {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl val_fld_1420 : ℕ}
    (h_ne_hyp_194 : val_fld_1420 = ⌈Real.log 2 / η⌉₊) (artin_galois_exists_lem_838 : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ((kl + val_fld_1420 : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
  have h2 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have hl : 0 ≤ Real.log ε⁻¹ := by
    rw [Real.log_inv]
    exact neg_nonneg.2 (Real.log_nonpos hε.le (by linarith))
  have he : 0 ≤ Real.log ε⁻¹ / η := div_nonneg hl hη.le
  have c1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by rw [artin_galois_exists_lem_838]; exact Nat.ceil_lt_add_one he
  have c2 : (val_fld_1420 : ℝ) < Real.log 2 / η + 1 := by rw [h_ne_hyp_194]; exact Nat.ceil_lt_add_one h2
  have d1 := mul_lt_mul_of_pos_right c1 hη
  have d2 := mul_lt_mul_of_pos_right c2 hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at d1 d2
  push_cast
  rw [add_mul]
  linarith

theorem core_arithmetic_le_of_log_lem_22 {h η ε : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    {m kl val_fld_1420 : ℕ} (hm : 1 ≤ m) (h_ne_hyp_194 : val_fld_1420 = ⌈Real.log 2 / η⌉₊) (artin_galois_exists_lem_838 : kl = ⌈Real.log ε⁻¹ / η⌉₊) (i : ℕ) :
    (coreArithmeticDef_1666 h η hh hη val_fld_128 kl val_fld_1420).CoreArithmeticNs2604 ((primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η) ∧
      AnalyticZeroFree.ConvexMeasureNs1910 m ((primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η) ∧
      (∀ j μ, (primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η j μ ≤ 1) ∧
      ∀ n : ℕ, m ≤ n → sumIntegralDef n ((primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η) ((primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η) ≤
        m * (Real.log ε⁻¹ + 2) := by
  have hP : (primePrimeDef_36 m η (-(kl : ℤ)) i).ConvexMeasureSitesNs2 m (-(kl : ℤ)) ⌈Real.log 2 / η⌉ := log_prop_lem_34 hm hη kl i
  have h0 : 0 ≤ Real.log 2 / η := div_nonneg (Real.log_nonneg one_le_two) hη.le
  have h_log_eq_hyp_46 : (⌈Real.log 2 / η⌉ : ℤ) = (val_fld_1420 : ℤ) := by
    rw [h_ne_hyp_194]
    first
      | exact (Int.natCast_ceil_eq_ceil h0).symm
      | exact (Nat.val_fld_1582 h0).symm
  have hβ : (0 : ℝ) < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have hst : (primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η =
      ((primePrimeDef_36 m η (-(kl : ℤ)) i).shift (kl : ℤ)).convex_measure_eq_lem_2594 (h * Real.exp (-(kl * η))) η := by
    rw [← AbelianHeightsNs136.exp_eq_lem_48 _ hβ hη (kl : ℤ)]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    have e0 : -((kl : ℝ) * η) + (((kl : ℤ) : ℝ)) * η = 0 := by push_cast; ring
    rw [e0, Real.exp_zero, mul_one]
  have h_coeff_eq_hyp_48 := core_arithmetic_prop_lem_2298 hP (kl : ℤ)
  have h_exists_hyp_350 : (coreArithmeticDef_1666 h η hh hη val_fld_128 kl val_fld_1420).CoreArithmeticNs2604 ((primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η) := by
    rw [hst]
    refine AbelianHeightsNs136.convex_measure_le_lem_3280 h_coeff_eq_hyp_48 (coreArithmeticDef_1666 h η hh hη val_fld_128 kl val_fld_1420) (by omega) ?_
    show ⌈Real.log 2 / η⌉ + (kl : ℤ) ≤ ((kl + val_fld_1420 : ℕ) : ℤ)
    rw [h_log_eq_hyp_46]
    push_cast
    omega
  have hIs := AbelianHeightsNs136.measurable_lt_lem_22 hP h η
  have h1 : ∀ j μ, (primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η j μ ≤ 1 := by
    intro j μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨h_exists_hyp_350, hIs, h1, fun n hn => ?_⟩
  have matrix_linear_mem_lem_1702 : sumIntegralDef n ((primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η) ((primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η) =
      sumIntegralDef m ((primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η) ((primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η) := by
    unfold sumIntegralDef
    symm
    refine Finset.sum_subset (Finset.range_mono hn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, (primePrimeDef_36 m η (-(kl : ℤ)) i).convex_measure_eq_lem_2594 h η j μ = 0 := by
      intro μ
      unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [matrix_linear_mem_lem_1702]
  refine (convex_measure_le_of_measurable_lem_44 h_exists_hyp_350 h1 hIs.1).trans ?_
  show (m : ℝ) * (((kl + val_fld_1420 : ℕ) : ℝ) * η) ≤ m * (Real.log ε⁻¹ + 2)
  have hl := log_lt_lem_6 hη hε hε' h_ne_hyp_194 artin_galois_exists_lem_838
  have h2 := Real.log_two_lt_d9
  exact mul_le_mul_of_nonneg_left (by norm_num at h2; linarith) (Nat.cast_nonneg m)

theorem exp_le_of_log_lem_20 {η ε : ℝ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {kl val_fld_1420 : ℕ}
    (h_ne_hyp_194 : val_fld_1420 = ⌈Real.log 2 / η⌉₊) (artin_galois_exists_lem_838 : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    Real.exp (((kl + val_fld_1420 : ℕ) : ℝ) * η) ≤ 3 / ε := by
  have hl := log_lt_lem_6 hη hε hε' h_ne_hyp_194 artin_galois_exists_lem_838
  have h32 : 1 - (3 / 2 : ℝ)⁻¹ ≤ Real.log (3 / 2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h32
  norm_num at h32
  calc Real.exp (((kl + val_fld_1420 : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 3) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 3 / ε := by
        rw [Real.exp_add, Real.exp_log (inv_pos.2 hε), Real.exp_log (by norm_num)]
        ring

end ArtinDedekindLSeries.Base.CoreArithmeticNs102.CoreArithmeticNs2154
