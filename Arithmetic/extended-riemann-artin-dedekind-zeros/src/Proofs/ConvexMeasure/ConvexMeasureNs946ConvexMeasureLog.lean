module

public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs946

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_prop_of_log_lem_22 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 m Q : ℕ} [NeZero Q] (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (h_card_lt_hyp : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (hmn : m ≤ sc.n)
    (hK : i₀ + val_fld_1420 ≤ g.K) (h_le_hyp_532 : ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ)) (d row : ℕ)
    {a a' : ℕ → ℝ → ℝ≥0} (ha : a = absDef_558 g i₀ kl val_fld_1420 m d row) (prop_fld_1970 : a' = a) (z : ZmodLogZmodStruct w sc Q a)
    (z' : ZmodLogZmodStruct w sc Q a') : PolynomialRingsNs52.MatrixLinearExpansionNs z.toConvexMeasureNs1988 z'.toConvexMeasureNs1988 (2 / sc.T) := by
  subst prop_fld_1970
  subst ha
  have val_fld_6406 : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)))
      hT.1
  have val_fld_2864 : 0 < sc.T := by linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with h_step_hyp_21154
  have hs0 : 0 ≤ s := Real.rpow_nonneg val_fld_2864.le _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌈s / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_1210 : s ≤ (A : ℝ) * Real.log 2 := by
    have h := Nat.le_ceil (s / Real.log 2)
    rw [← hA] at h
    exact (div_le_iff₀ polynomial_rings_mem_of_mvpoly_poly_lem_170).1 h
  have h_log_le_hyp_80 : (A : ℝ) * Real.log 2 ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg hs0 polynomial_rings_mem_of_mvpoly_poly_lem_170.le)
    rw [← hA] at h
    have h2 := mul_le_mul_of_nonneg_right h.le polynomial_rings_mem_of_mvpoly_poly_lem_170.le
    rwa [add_mul, div_mul_cancel₀ _ polynomial_rings_mem_of_mvpoly_poly_lem_170.ne', one_mul] at h2
  have h_le_hyp_8376 : sc.T ≤ (B : ℝ) := hB ▸ Nat.le_ceil _
  have h_le_hyp_806 : (B : ℝ) ≤ 2 * sc.T := by
    have h := Nat.ceil_lt_add_one val_fld_2864.le
    rw [← hB] at h
    linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have h_log_le_hyp_332 : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have h_log_le_hyp_404 : Real.log B ≤ Real.log 2 + Real.log sc.T := by
    rw [← Real.log_mul (by norm_num) val_fld_2864.ne']
    exact Real.log_le_log hB0 h_le_hyp_806
  have h_log_le_hyp_690 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) val_fld_6406
  obtain ⟨IsValProdExistsPred, h_le_hyp_5894⟩ : ∃ IsValProdExistsPred : ℕ, IsValProdExistsPred = 2 ^ A * B ^ 10 := ⟨_, rfl⟩
  have h_le_hyp_3668 : 0 < B := by exact_mod_cast hB0
  have h_lt_hyp_1216 : 0 < IsValProdExistsPred := by rw [h_le_hyp_5894]; positivity
  haveI : NeZero IsValProdExistsPred := ⟨h_lt_hyp_1216.ne'⟩
  have h_eq_hyp_3996 : (IsValProdExistsPred : ℝ) = 2 ^ A * (B : ℝ) ^ 10 := by rw [h_le_hyp_5894]; push_cast; ring
  have h_log_hyp_502 : Real.log IsValProdExistsPred = A * Real.log 2 + 10 * Real.log B := by
    rw [h_eq_hyp_3996, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlo : s ≤ Real.log IsValProdExistsPred := by rw [h_log_hyp_502]; linarith
  have hhi : Real.log IsValProdExistsPred ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [h_log_hyp_502]; linarith
  have h_eq_hyp_6070 : (Q : ℝ) * sc.T ^ 10 ≤ IsValProdExistsPred := by
    have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h1 : (Q : ℝ) ≤ 2 ^ A := by
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log h_lt_hyp_742).symm
        _ ≤ Real.exp (A * Real.log 2) := Real.exp_le_exp.2 (hQ.trans h_le_hyp_1210)
        _ = 2 ^ A := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have h2 : sc.T ^ 10 ≤ (B : ℝ) ^ 10 := pow_le_pow_left₀ val_fld_2864.le h_le_hyp_8376 10
    rw [h_eq_hyp_3996]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  obtain ⟨hst, core_arithmetic_prop_lem_1342, hle⟩ :=
    convex_measure_le_lem_74 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) (m := m) hK (n := m) le_rfl d row
  have h_le_hyp_1992 : ∀ j μ, IsSumLePred24 g i₀ kl val_fld_1420 m row j μ = 0 ∨ IsSumLePred24 g i₀ kl val_fld_1420 m row j μ = 1 :=
    (convex_measure_eq_zero_lem_56 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) hK (n := m) (k := m) (row := row) le_rfl).2.2
  have h_val_hyp_138 : ∀ j μ, absDef_558 g i₀ kl val_fld_1420 m d row j μ ≤ 1 := fun j μ =>
    (hle j μ).trans (by rcases h_le_hyp_1992 j μ with h | h <;> simp [h])
  have hsupp : ∀ j μ, absDef_558 g i₀ kl val_fld_1420 m d row j μ ≠ 0 →
      ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), μ ∈ g.absDef_114 i := by
    intro j μ h0
    have hs : IsSumLePred24 g i₀ kl val_fld_1420 m row j μ ≠ 0 := fun h =>
      h0 (le_antisymm ((hle j μ).trans h.le) (by positivity))
    simp only [IsSumLePred24] at hs
    obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    split_ifs at coeff_ne_zero_of_val_lem with hc
    · exact coeff_ne_zero_of_val_lem (Set.indicator_apply_eq_zero.2 fun h => absurd h hμ)
    · exact coeff_ne_zero_of_val_lem rfl
  obtain ⟨J⟩ := (h_le_hyp_532 _ hst core_arithmetic_prop_lem_1342 h_val_hyp_138 hsupp).1 IsValProdExistsPred hlo hhi
  exact ArtinDedekindLSeries.ConvexMeasureNs1482.convex_measure_prop_of_log_lem_74 h_eq_hyp_6070 hhi J z z'

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs946
