module

public import Proofs.Measure.MeasurePolyZmod6

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1219

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs1905 aux_sym_10207.Filter aux_sym_10207.Filter.AuxNs857

private theorem nnreal_lt_lem_13 {r : ℕ} (f : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) (μ : ℝ) :
    auxDef_280 r r f i m μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) := by
  simp only [auxDef_280, aux_sym_9833.Cone.auxDef_5939, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> simp

private theorem of_measurable_nnreal_lem_5 {r n : ℕ} (hrn : r ≤ n) {f : ℝ → ℝ≥0} (hf : Measurable f) (a : ℝ≥0)
    (aux_sym_8343 : ∀ μ, f μ ≤ a) : auxDef_3059 n (auxDef_280 r r f) := by
  intro i
  refine ⟨fun m => ?_, ⟨r * a, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · rw [show auxDef_280 r r f i m = fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) from
      funext (nnreal_lt_lem_13 f i m)]
    by_cases h : m < r
    · simp only [h, ↓reduceIte]
      exact measurable_const.mul hf
    · simp only [h, ↓reduceIte]
      exact measurable_const
  · rw [nnreal_lt_lem_13]
    refine mul_le_mul' (by exact_mod_cast Nat.sub_le r i) ?_
    split_ifs
    · exact aux_sym_8343 μ
    · exact zero_le
  · rw [nnreal_lt_lem_13, nnreal_lt_lem_13]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [nnreal_lt_lem_13]
    have h : ¬ m < r := by omega
    simp [h]

private theorem of_nnreal_lem_476 (p : ℕ) {r : ℕ} (f : ℝ → ℝ≥0) : AuxNs3837 p (auxDef_280 r r f) := by
  intro i j μ _
  rw [nnreal_lt_lem_13, nnreal_lt_lem_13]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  exact_mod_cast (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega :
    r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ))

theorem measurable_nnreal_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥)
    (a : ℝ≥0) (k : ℕ) :
    auxDef_3059 n (auxDef_280 r r (nnrealIndicatorDef_6 a k 𝒥)) ∧ AuxNs3837 p (auxDef_280 r r (nnrealIndicatorDef_6 a k 𝒥)) ∧
      auxDef_3059 n (auxDef_280 r r (nnrealIndicatorDef_10 a k 𝒥)) ∧ AuxNs3837 p (auxDef_280 r r (nnrealIndicatorDef_10 a k 𝒥)) ∧
      nnrealDef_23 p (fun μ => ((k : ℝ) * μ).toNNReal) (auxDef_280 r r (nnrealIndicatorDef_6 a k 𝒥)) ∧
      (k = 0 → auxDef_280 r r (nnrealIndicatorDef_6 a k 𝒥) = 0) ∧
      auxDef_280 r r (nnrealIndicatorDef_6 a k 𝒥) + auxDef_280 r r (nnrealIndicatorDef_10 a k 𝒥) = a • auxDef_280 r r (𝒥.indicator fun _ => (1 : ℝ≥0)) ∧
      Measurable (nnrealIndicatorDef_6 a k 𝒥) ∧ Measurable (nnrealIndicatorDef_10 a k 𝒥) := by
  classical
  have aux_sym_7610 : Measurable (nnrealIndicatorDef_6 a k 𝒥) :=
    (measurable_const.min (measurable_const.mul measurable_id).real_toNNReal).indicator h_step_6528
  have hrm : Measurable (nnrealIndicatorDef_10 a k 𝒥) :=
    (measurable_const.sub (measurable_const.mul measurable_id).real_toNNReal).indicator h_step_6528
  have hca : ∀ μ, nnrealIndicatorDef_6 a k 𝒥 μ ≤ a := by
    intro μ
    rw [nnrealIndicatorDef_6, Set.indicator_apply]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have h_step_54076 : ∀ μ, nnrealIndicatorDef_6 a k 𝒥 μ ≤ ((k : ℝ) * μ).toNNReal := by
    intro μ
    rw [nnrealIndicatorDef_6, Set.indicator_apply]
    split_ifs
    · exact min_le_right _ _
    · exact zero_le
  have hra : ∀ μ, nnrealIndicatorDef_10 a k 𝒥 μ ≤ a := by
    intro μ
    rw [nnrealIndicatorDef_10, Set.indicator_apply]
    split_ifs
    · exact tsub_le_self
    · exact zero_le
  refine ⟨of_measurable_nnreal_lem_5 hrn aux_sym_7610 a hca, of_nnreal_lem_476 p _, of_measurable_nnreal_lem_5 hrn hrm a hra, of_nnreal_lem_476 p _, ?_, ?_, ?_,
    aux_sym_7610, hrm⟩
  · intro i j μ _
    rw [nnreal_lt_lem_13, nnreal_lt_lem_13]
    have hi : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add le_rfl ?_
    split_ifs
    · exact h_step_54076 μ
    · exact zero_le
  · rintro rfl
    funext i j μ
    rw [nnreal_lt_lem_13]
    simp [nnrealIndicatorDef_6, min_eq_right (zero_le : (0 : ℝ≥0) ≤ a)]
  · funext i j μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [nnreal_lt_lem_13, nnreal_lt_lem_13, nnreal_lt_lem_13]
    have key : nnrealIndicatorDef_6 a k 𝒥 μ + nnrealIndicatorDef_10 a k 𝒥 μ = a * 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ := by
      by_cases h : μ ∈ 𝒥
      · simp only [nnrealIndicatorDef_6, nnrealIndicatorDef_10, Set.indicator_of_mem h, mul_one]
        rw [add_comm]
        exact tsub_add_min
      · simp [nnrealIndicatorDef_6, nnrealIndicatorDef_10, h]
    split_ifs
    · rw [← mul_add, key]
      ring
    · simp

end aux_sym_10207.Filter.AuxNs1219
