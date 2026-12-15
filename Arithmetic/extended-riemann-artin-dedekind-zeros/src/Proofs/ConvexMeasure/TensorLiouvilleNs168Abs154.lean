module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168WittSubspace860
public import Proofs.CoreArithmetic.TensorLiouvilleNs168Sum32
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J h_step_hyp_42744 h_step_hyp_34268 lo U h_step_hyp_60304 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682 combinatoricsGraphDef_198 IsMvpolyPolyTotDegEqZeroPred2 MatrixLinearNs1982 h_step_hyp_25202 h_step_hyp_50756 h_step_hyp_26622 h_step_hyp_35358 h_step_hyp_60250 h_step_hyp_42322 h_step_hyp_43462 h_step_hyp_33124 h_step_hyp_16284 h_step_hyp_18598 h_step_hyp_36820 : ℝ}

namespace CombinatoricsGraphNs26

def absDef_154 (e : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => e
  | k + 1 => IsConvexMeasureLtPred6 (absDef_154 e k) k

theorem convex_measure_eq_zero_lem_428 (e : ℕ → ℕ) (k : ℕ) : absDef_154 e (k + 1) = IsConvexMeasureLtPred6 (absDef_154 e k) k := rfl

theorem convex_measure_eq_zero_lem_1084 (e : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    absDef_154 e k j = if j = 0 then e 0 - 1 else if j = k then e k + 1 else e j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | core_arithmetic_exists_lem_758
    · rw [convex_measure_eq_zero_lem_428]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [absDef_154, IsConvexMeasureLtPred6]
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp [absDef_154, IsConvexMeasureLtPred6]
        · simp [absDef_154, IsConvexMeasureLtPred6, Function.update_apply, hj0, hj1]
    · have h_le_hyp_568 : k ≠ 0 := core_arithmetic_exists_lem_758.ne'
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [convex_measure_eq_zero_lem_428, IsConvexMeasureLtPred6, Function.update_apply, ih core_arithmetic_exists_lem_758, h_le_hyp_568, h_le_hyp_568.symm]
      · rcases eq_or_ne j k with rfl | hjk
        · simp [convex_measure_eq_zero_lem_428, IsConvexMeasureLtPred6, Function.update_apply, ih core_arithmetic_exists_lem_758, hj0, h_le_hyp_568]
        · rcases eq_or_ne j (k + 1) with rfl | h_step_hyp_40872
          · simp [convex_measure_eq_zero_lem_428, IsConvexMeasureLtPred6, Function.update_apply, ih core_arithmetic_exists_lem_758, h_le_hyp_568]
          · simp [convex_measure_eq_zero_lem_428, IsConvexMeasureLtPred6, Function.update_apply, ih core_arithmetic_exists_lem_758, hj0, hjk, h_step_hyp_40872]

theorem exp_le_lem_110 (hη : 0 ≤ η) {a b : ℕ} (hab : a ≤ b) : wittSubspaceDef_860 η m f a ≤ wittSubspaceDef_860 η m f b := by
  unfold wittSubspaceDef_860 AbelianHeightsNs136.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
  simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
  split_ifs <;> simp <;> omega

theorem exp_le_lem_14 (hη : 0 ≤ η) (s : ℕ) : 0 ≤ wittSubspaceDef_860 η m f s := by
  unfold wittSubspaceDef_860 AbelianHeightsNs136.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))

theorem exp_eventually_lem_18 {e : ℕ → ℕ} (he0 : 1 ≤ e 0) (h_card_lt_hyp : ∀ α ≤ m, h_step_hyp_42744 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_step_hyp_34268) (k : ℕ) :
    ∀ α ≤ m, h_step_hyp_42744 ≤ absDef_154 e k α ∧ (absDef_154 e k α : ℝ) + 1 ≤ h_step_hyp_34268 := by
  intro α hα
  obtain ⟨h1, h2⟩ := h_card_lt_hyp α hα
  rcases Nat.eq_zero_or_pos k with rfl | core_arithmetic_exists_lem_758
  · exact ⟨by simp only [absDef_154]; linarith, by simp only [absDef_154]; linarith⟩
  · rw [convex_measure_eq_zero_lem_1084 e core_arithmetic_exists_lem_758 α]
    split_ifs with ha0 hak
    · subst ha0
      rw [Nat.cast_sub he0]; push_cast
      exact ⟨by linarith, by linarith⟩
    · subst hak; push_cast
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

theorem convex_measure_le_lem_3174 {e : ℕ → ℕ} {S k : ℕ} (val_fld_2332 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (h_step_hyp_19120 : k < S) : Hn * J * 2 ^ absDef_154 e k k ≤ (2 : ℝ) ^ absDef_154 e k (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | core_arithmetic_exists_lem_758
  · have hg := val_fld_2332 0 h_step_hyp_19120
    show Hn * J * 2 ^ e 0 ≤ (2 : ℝ) ^ e (0 + 1)
    have hp : (0 : ℝ) < 2 ^ e 0 := by positivity
    have hq : (0 : ℝ) < 2 ^ e (0 + 1) := by positivity
    rw [pow_succ] at hg
    by_cases h_le_hyp_15222 : 0 ≤ Hn * J
    · linarith [mul_nonneg h_le_hyp_15222 hp.le]
    · linarith [mul_neg_of_neg_of_pos (not_le.mp h_le_hyp_15222) hp]
  · rw [convex_measure_eq_zero_lem_1084 e core_arithmetic_exists_lem_758 k, convex_measure_eq_zero_lem_1084 e core_arithmetic_exists_lem_758 (k + 1)]
    simpa [core_arithmetic_exists_lem_758.ne'] using val_fld_2332 k h_step_hyp_19120

theorem card_le_lem_296 {A : ℝ≥0} {S k : ℕ} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A) (hk : k ≤ S) :
    ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) = A - 2 * k * θ := by
  have h_le_hyp_5810 : (k : ℝ) ≤ S := by exact_mod_cast hk
  have hle : 2 * (k : ℝ≥0) * θ ≤ A := by
    rw [← NNReal.coe_le_coe]; push_cast
    have := mul_le_mul_of_nonneg_right h_le_hyp_5810 θ.coe_nonneg
    linarith
  rw [NNReal.coe_sub hle]; push_cast; ring

theorem mvpolyPolyIdealDef (hh : 0 ≤ h) (hη : 0 ≤ η) {A : ℝ≥0} (hA1 : A ≤ 1) {S k : ℕ} (hk : k ≤ S) :
    (A : ℝ) * h * (wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0) * Real.log 2 ≤ h * wittSubspaceDef_860 η m f S * Real.log 2 := by
  have diff_on_diff_exists_lem_8 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_hyp_8172 : (A : ℝ) ≤ 1 := by exact_mod_cast hA1
  have hx : 0 ≤ wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0 := sub_nonneg.2 (exp_le_lem_110 hη (Nat.zero_le k))
  have h_step_hyp_19120 := exp_le_lem_110 (m := m) (f := f) hη hk
  have h_ne_zero_hyp_608 := exp_le_lem_14 (m := m) (f := f) hη 0
  calc (A : ℝ) * h * (wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0) * Real.log 2
      = A * (h * (wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0) * Real.log 2) := by ring
    _ ≤ 1 * (h * (wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0) * Real.log 2) :=
        mul_le_mul_of_nonneg_right h_le_hyp_8172 (mul_nonneg (mul_nonneg hh hx) diff_on_diff_exists_lem_8.le)
    _ ≤ h * wittSubspaceDef_860 η m f S * Real.log 2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hh) diff_on_diff_exists_lem_8.le

theorem convex_measure_prop_of_log_lem_72 (h_step_hyp_61474 : IsConvexMeasurePropPred32 w sc h η m f θ Hn J h_step_hyp_42744 h_step_hyp_34268 lo U h_step_hyp_60304 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682 combinatoricsGraphDef_198 IsMvpolyPolyTotDegEqZeroPred2 MatrixLinearNs1982 h_step_hyp_25202 h_step_hyp_50756 h_step_hyp_26622 h_step_hyp_18598)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (h_step_hyp_57186 : S ≤ m)
    (val_fld_2332 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (h_card_lt_hyp : ∀ α ≤ m, h_step_hyp_42744 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_step_hyp_34268) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * wittSubspaceDef_860 η m f S * Real.log 2 + S * combinatoricsGraphDef_198 + h_step_hyp_35358 ≤ h_step_hyp_60304) (hR : R + S * IsMvpolyPolyTotDegEqZeroPred2 + h_step_hyp_60250 ≤ h_step_hyp_34208)
    (h_le_hyp_1724 : 0 ≤ o) (ho : o + S * MatrixLinearNs1982 + h_step_hyp_42322 ≤ h_step_hyp_53202) (hε0 : 0 ≤ ε) (hε : ε + S * h_step_hyp_25202 ≤ h_step_hyp_5682)
    (h_step_hyp_8816 : 0 ≤ MatrixLinearNs1982) (h_step_hyp_48708 : 0 ≤ h_step_hyp_25202) (h_step_hyp_15468 : 0 ≤ combinatoricsGraphDef_198) (h_le_hyp_4222 : 0 ≤ h_step_hyp_35358) (hKr : 0 ≤ IsMvpolyPolyTotDegEqZeroPred2) (h_le_hyp_1978 : 0 ≤ h_step_hyp_60250)
    (h_le_hyp_12542 : 0 ≤ h_step_hyp_42322) (hUc : Uc ≤ U) (hU : h_step_hyp_34268 * Real.log 2 + h_step_hyp_18598 + h_step_hyp_36820 + S * h_step_hyp_50756 + h_step_hyp_33124 ≤ Uc)
    (hKu : 0 ≤ h_step_hyp_50756) (h_le_hyp_6884 : 0 ≤ h_step_hyp_33124) (h_le_hyp_2152 : 0 ≤ h_step_hyp_36820) (st : ConvexMeasureStruct36 w sc h η m f e A D R o ε) (k : ℕ)
    (hk : k ≤ S) :
    ∃ st' : ConvexMeasureStruct36 w sc h η m f (absDef_154 e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0) * Real.log 2 + k * combinatoricsGraphDef_198) (R + k * IsMvpolyPolyTotDegEqZeroPred2) (o + k * MatrixLinearNs1982)
      (ε + k * h_step_hyp_25202),
      ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 A (convexMeasureDef_310 m f))) st.y lo Uc δ →
        ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 (A - 2 * (k : ℝ≥0) * θ) (convexMeasureDef_310 m f))) st'.y lo (Uc - k * h_step_hyp_50756)
          (δ + k * h_step_hyp_26622) := by
  have diff_on_diff_exists_lem_8 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  induction k with
  | zero =>
    have h0 : A - 2 * ((0 : ℕ) : ℝ≥0) * θ = A := by simp
    rw [h0]
    obtain ⟨s', hs'⟩ := AbelianHeightsNs16.mono
      (D' := D + A * h * (wittSubspaceDef_860 η m f 0 - wittSubspaceDef_860 η m f 0) * Real.log 2 + ((0 : ℕ) : ℝ) * combinatoricsGraphDef_198)
      (R' := R + ((0 : ℕ) : ℝ) * IsMvpolyPolyTotDegEqZeroPred2) (o' := o + ((0 : ℕ) : ℝ) * MatrixLinearNs1982) (ε' := ε + ((0 : ℕ) : ℝ) * h_step_hyp_25202)
      (by simp) (by simp) (by simp) (by simp) st
    refine ⟨s', fun δ hδ => ?_⟩
    rw [hs']
    exact convex_measure_prop_lem_32 (by simp) (by simp) hδ
  | succ k ih =>
    have h_step_hyp_19120 : k < S := hk
    obtain ⟨sk, hsk⟩ := ih h_step_hyp_19120.le
    have h_eq_hyp_6122 := card_le_lem_296 (θ := θ) hA h_step_hyp_19120.le
    have h_le_hyp_5810 : (k : ℝ) + 1 ≤ S := by exact_mod_cast hk
    have artin_galois_eq_lem_8704 : k < m := lt_of_lt_of_le h_step_hyp_19120 h_step_hyp_57186
    have h1 : 1 ≤ absDef_154 e k k := by
      rcases Nat.eq_zero_or_pos k with rfl | core_arithmetic_exists_lem_758
      · exact he0
      · rw [convex_measure_eq_zero_lem_1084 e core_arithmetic_exists_lem_758]; split_ifs <;> omega
    have polynomial_rings_lt_lem_106 : 1 / 2 + 2 * (θ : ℝ) ≤ ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) := by
      rw [h_eq_hyp_6122]
      have := mul_le_mul_of_nonneg_right h_le_hyp_5810 h_ne_zero_hyp_2022
      linarith
    have matrix_linear_eq_lem_2406 : A - 2 * (k : ℝ≥0) * θ ≤ 1 := tsub_le_self.trans hA1
    have hx : 0 ≤ wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0 := sub_nonneg.2 (exp_le_lem_110 hη (Nat.zero_le k))
    have h_le_hyp_11974 : 0 ≤ D + A * h * (wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0) * Real.log 2 + k * combinatoricsGraphDef_198 := by
      have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hx) diff_on_diff_exists_lem_8.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_step_hyp_15468
      linarith
    have h_step_hyp_4756 : D + A * h * (wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0) * Real.log 2 + k * combinatoricsGraphDef_198
        + h * wittSubspaceDef_860 η m f (k + 1) * Real.log 2 + combinatoricsGraphDef_198 ≤ h_step_hyp_60304 := by
      have e1 := mvpolyPolyIdealDef (m := m) (f := f) hh hη hA1 h_step_hyp_19120.le
      have e2 : h * wittSubspaceDef_860 η m f (k + 1) * Real.log 2 ≤ h * wittSubspaceDef_860 η m f S * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_lem_110 hη hk) hh) diff_on_diff_exists_lem_8.le
      have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right h_le_hyp_5810 h_step_hyp_15468
      linarith
    have h_mem_hyp_4110 : R + k * IsMvpolyPolyTotDegEqZeroPred2 + IsMvpolyPolyTotDegEqZeroPred2 ≤ h_step_hyp_34208 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_5810 hKr; linarith
    have h_le_hyp_6512 : 0 ≤ o + k * MatrixLinearNs1982 := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_step_hyp_8816; linarith
    have h_le_hyp_11572 : o + k * MatrixLinearNs1982 + MatrixLinearNs1982 ≤ h_step_hyp_53202 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_5810 h_step_hyp_8816; linarith
    have h_le_hyp_5794 : 0 ≤ ε + k * h_step_hyp_25202 := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_step_hyp_48708; linarith
    have h_le_hyp_11878 : ε + k * h_step_hyp_25202 ≤ h_step_hyp_5682 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_5810 h_step_hyp_48708; linarith
    have h_le_hyp_13426 : Uc - k * h_step_hyp_50756 ≤ U := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hKu; linarith
    have h_step_hyp_25466 : h_step_hyp_34268 * Real.log 2 + h_step_hyp_18598 ≤ Uc - k * h_step_hyp_50756 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_5810 hKu; linarith
    obtain ⟨s1, hs1⟩ := h_step_hyp_61474 k (absDef_154 e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0) * Real.log 2 + k * combinatoricsGraphDef_198) (R + k * IsMvpolyPolyTotDegEqZeroPred2) (o + k * MatrixLinearNs1982)
      (ε + k * h_step_hyp_25202) (Uc - k * h_step_hyp_50756) artin_galois_eq_lem_8704 h1 (convex_measure_le_lem_3174 val_fld_2332 h_step_hyp_19120) (exp_eventually_lem_18 he0 h_card_lt_hyp k) polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 h_le_hyp_11974 h_step_hyp_4756 h_mem_hyp_4110 h_le_hyp_6512 h_le_hyp_11572 h_le_hyp_5794 h_le_hyp_11878
      h_le_hyp_13426 h_step_hyp_25466 sk
    have h_step_hyp_12108 : A - 2 * (k : ℝ≥0) * θ - 2 * θ = A - 2 * ((k + 1 : ℕ) : ℝ≥0) * θ := by
      rw [tsub_tsub]; congr 1; push_cast; ring
    rw [← h_step_hyp_12108, convex_measure_eq_zero_lem_428]
    have hD' : D + A * h * (wittSubspaceDef_860 η m f k - wittSubspaceDef_860 η m f 0) * Real.log 2 + k * combinatoricsGraphDef_198 +
        ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) * h * (wittSubspaceDef_860 η m f (k + 1) - wittSubspaceDef_860 η m f k) * Real.log 2 + combinatoricsGraphDef_198 ≤
        D + A * h * (wittSubspaceDef_860 η m f (k + 1) - wittSubspaceDef_860 η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * combinatoricsGraphDef_198 := by
      rw [h_eq_hyp_6122]
      have hΔ : 0 ≤ h * (wittSubspaceDef_860 η m f (k + 1) - wittSubspaceDef_860 η m f k) * Real.log 2 :=
        mul_nonneg (mul_nonneg hh (sub_nonneg.2 (exp_le_lem_110 hη (Nat.le_succ k)))) diff_on_diff_exists_lem_8.le
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_ne_zero_hyp_2022) hΔ
      push_cast
      linarith
    obtain ⟨s2, det_eq_lem_132⟩ := AbelianHeightsNs16.mono
      (D' := D + A * h * (wittSubspaceDef_860 η m f (k + 1) - wittSubspaceDef_860 η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * combinatoricsGraphDef_198)
      (R' := R + ((k + 1 : ℕ) : ℝ) * IsMvpolyPolyTotDegEqZeroPred2) (o' := o + ((k + 1 : ℕ) : ℝ) * MatrixLinearNs1982)
      (ε' := ε + ((k + 1 : ℕ) : ℝ) * h_step_hyp_25202) hD' (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) s1
    refine ⟨s2, fun δ hδ => ?_⟩
    rw [det_eq_lem_132]
    exact convex_measure_prop_lem_32 (by push_cast; linarith) (by push_cast; linarith) (hs1 (δ + k * h_step_hyp_26622) (hsk δ hδ))

end CombinatoricsGraphNs26

open CombinatoricsGraphNs26 in
theorem convex_measure_prop_lem_736 (h_step_hyp_61474 : IsConvexMeasurePropPred32 w sc h η m f θ Hn J h_step_hyp_42744 h_step_hyp_34268 lo U h_step_hyp_60304 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682 combinatoricsGraphDef_198 IsMvpolyPolyTotDegEqZeroPred2 MatrixLinearNs1982 h_step_hyp_25202 h_step_hyp_50756 h_step_hyp_26622 h_step_hyp_18598)
    (h_step_hyp_3392 : IsConvexMeasurePropPred16 w sc h η m f h_step_hyp_42744 h_step_hyp_34268 lo U h_step_hyp_60304 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_35358 h_step_hyp_60250 h_step_hyp_42322 h_step_hyp_43462 h_step_hyp_33124 h_step_hyp_16284 h_step_hyp_36820)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (hS1 : 1 ≤ S) (h_step_hyp_57186 : S ≤ m)
    (val_fld_2332 : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (h_card_lt_hyp : ∀ α ≤ m, h_step_hyp_42744 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ h_step_hyp_34268) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * wittSubspaceDef_860 η m f S * Real.log 2 + S * combinatoricsGraphDef_198 + h_step_hyp_35358 ≤ h_step_hyp_60304) (hR : R + S * IsMvpolyPolyTotDegEqZeroPred2 + h_step_hyp_60250 ≤ h_step_hyp_34208)
    (h_le_hyp_1724 : 0 ≤ o) (ho : o + S * MatrixLinearNs1982 + h_step_hyp_42322 ≤ h_step_hyp_53202) (hε0 : 0 ≤ ε) (hε : ε + S * h_step_hyp_25202 ≤ h_step_hyp_5682)
    (h_step_hyp_8816 : 0 ≤ MatrixLinearNs1982) (h_step_hyp_48708 : 0 ≤ h_step_hyp_25202) (h_step_hyp_15468 : 0 ≤ combinatoricsGraphDef_198) (h_le_hyp_4222 : 0 ≤ h_step_hyp_35358) (hKr : 0 ≤ IsMvpolyPolyTotDegEqZeroPred2) (h_le_hyp_1978 : 0 ≤ h_step_hyp_60250) (h_le_hyp_12542 : 0 ≤ h_step_hyp_42322) (hUc : Uc ≤ U) (hU : h_step_hyp_34268 * Real.log 2 + h_step_hyp_18598 + h_step_hyp_36820 + S * h_step_hyp_50756 + h_step_hyp_33124 ≤ Uc)
    (hKu : 0 ≤ h_step_hyp_50756) (h_le_hyp_6884 : 0 ≤ h_step_hyp_33124) (h_le_hyp_10658 : 0 ≤ h_step_hyp_18598) (h_le_hyp_2152 : 0 ≤ h_step_hyp_36820) (st : ConvexMeasureStruct36 w sc h η m f e A D R o ε) :
    ∃ st' : ConvexMeasureStruct36 w sc h η m f (sumDef_32 e S) (A - 2 * S * θ)
        (D + A * h * wittSubspaceDef_860 η m f S * Real.log 2 + S * combinatoricsGraphDef_198 + h_step_hyp_35358) (R + S * IsMvpolyPolyTotDegEqZeroPred2 + h_step_hyp_60250) (o + S * MatrixLinearNs1982 + h_step_hyp_42322)
        (ε + S * h_step_hyp_25202 + h_step_hyp_43462),
      ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 A (convexMeasureDef_310 m f))) st.y lo Uc δ →
        ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 (A - 2 * S * θ) (convexMeasureDef_310 m f))) st'.y lo (Uc - S * h_step_hyp_50756 - h_step_hyp_33124)
          (δ + S * h_step_hyp_26622 + h_step_hyp_16284) := by
  have diff_on_diff_exists_lem_8 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_hyp_39036 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  obtain ⟨coreArithmeticDef_2286, hsS⟩ := convex_measure_prop_of_log_lem_72 h_step_hyp_61474 hh hη he0 h_step_hyp_57186 val_fld_2332 h_card_lt_hyp hA hA1 hD0 hD hR h_le_hyp_1724 ho hε0 hε h_step_hyp_8816 h_step_hyp_48708 h_step_hyp_15468 h_le_hyp_4222
    hKr h_le_hyp_1978 h_le_hyp_12542 hUc hU hKu h_le_hyp_6884 h_le_hyp_2152 st S le_rfl
  have h_step_hyp_15258 : D + A * h * (wittSubspaceDef_860 η m f S - wittSubspaceDef_860 η m f 0) * Real.log 2 + S * combinatoricsGraphDef_198 + h_step_hyp_35358 ≤ h_step_hyp_60304 := by
    have e1 := mvpolyPolyIdealDef (m := m) (f := f) hh hη hA1 (le_refl S)
    have e2 : 0 ≤ h * wittSubspaceDef_860 η m f S * Real.log 2 :=
      mul_nonneg (mul_nonneg hh (exp_le_lem_14 hη S)) diff_on_diff_exists_lem_8.le
    linarith
  have h_le_hyp_13738 : 0 ≤ D + A * h * (wittSubspaceDef_860 η m f S - wittSubspaceDef_860 η m f 0) * Real.log 2 + S * combinatoricsGraphDef_198 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh)
      (sub_nonneg.2 (exp_le_lem_110 (m := m) (f := f) hη (Nat.zero_le S)))) diff_on_diff_exists_lem_8.le
    have := mul_nonneg h_step_hyp_39036 h_step_hyp_15468
    linarith
  obtain ⟨witt_subspace_eq_lem_2272, h_le_hyp_13608⟩ := h_step_hyp_3392 (e 0) (absDef_154 e S) (A - 2 * (S : ℝ≥0) * θ)
    (D + A * h * (wittSubspaceDef_860 η m f S - wittSubspaceDef_860 η m f 0) * Real.log 2 + S * combinatoricsGraphDef_198) (R + S * IsMvpolyPolyTotDegEqZeroPred2) (o + S * MatrixLinearNs1982)
    (ε + S * h_step_hyp_25202) (Uc - S * h_step_hyp_50756) (exp_eventually_lem_18 he0 h_card_lt_hyp S)
    ⟨by linarith [(h_card_lt_hyp 0 (Nat.zero_le m)).1], by linarith [(h_card_lt_hyp 0 (Nat.zero_le m)).2]⟩
    (tsub_le_self.trans hA1) h_le_hyp_13738 h_step_hyp_15258 hR (by have := mul_nonneg h_step_hyp_39036 h_step_hyp_8816; linarith) ho
    (by have := mul_nonneg h_step_hyp_39036 hKu; linarith) (by linarith) coreArithmeticDef_2286
  have h_eq_hyp_1168 : Function.update (absDef_154 e S) 0 (e 0) = sumDef_32 e S := by
    funext j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [sumDef_32, (show S ≠ 0 by omega).symm]
    · simp [sumDef_32, Function.update_apply, convex_measure_eq_zero_lem_1084 e hS1, hj0]
  rw [← h_eq_hyp_1168]
  have hfin : D + A * h * (wittSubspaceDef_860 η m f S - wittSubspaceDef_860 η m f 0) * Real.log 2 + S * combinatoricsGraphDef_198 + h_step_hyp_35358 ≤
      D + A * h * wittSubspaceDef_860 η m f S * Real.log 2 + S * combinatoricsGraphDef_198 + h_step_hyp_35358 := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) (exp_le_lem_14 (m := m) (f := f) hη 0)) diff_on_diff_exists_lem_8.le
    linarith
  obtain ⟨witt_subspace_eq_lem_3180, h_le_hyp_1842⟩ := AbelianHeightsNs16.mono (D' := D + A * h * wittSubspaceDef_860 η m f S * Real.log 2 + S * combinatoricsGraphDef_198 + h_step_hyp_35358)
    (R' := R + S * IsMvpolyPolyTotDegEqZeroPred2 + h_step_hyp_60250) (o' := o + S * MatrixLinearNs1982 + h_step_hyp_42322) (ε' := ε + S * h_step_hyp_25202 + h_step_hyp_43462) hfin le_rfl le_rfl le_rfl witt_subspace_eq_lem_2272
  refine ⟨witt_subspace_eq_lem_3180, fun δ hδ => ?_⟩
  rw [h_le_hyp_1842]
  exact h_le_hyp_13608 _ (hsS δ hδ)

end ArtinDedekindLSeries.TensorLiouvilleNs168
