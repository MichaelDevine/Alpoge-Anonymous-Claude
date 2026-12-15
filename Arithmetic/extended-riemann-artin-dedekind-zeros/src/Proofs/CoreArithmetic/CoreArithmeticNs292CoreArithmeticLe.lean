module

public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmetic1914

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs292

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ}

private theorem core_arithmetic_le_lem_654 {r : ℕ} (i : Fin r) : ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.castSucc = ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ + 1 := by
  simp only [ArtinDedekindLSeries.ConvexMeasureNs188.rho]
  rw [show ((i.castSucc : Fin (r + 1)) : ℕ) = (i : ℕ) from rfl,
    show ((i.succ : Fin (r + 1)) : ℕ) = (i : ℕ) + 1 from rfl]
  push_cast
  ring

private theorem core_arithmetic_le_lem_5780 {r : ℕ} {k : ℝ} (core_arithmetic_exists_lem_758 : 0 ≤ k) (i : Fin r) :
    ((r : ℝ) / 2 + k * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ).toNNReal ≤ ((r : ℝ) / 2 + k * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.castSucc).toNNReal := by
  apply Real.toNNReal_le_toNNReal
  rw [core_arithmetic_le_lem_654]
  have : k * (ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ + 1) = k * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ + k := by ring
  linarith

private theorem matrix_linear_le_lem_1804 {r : ℕ} {k : ℝ} (schemes_curves_mem_lem_272 : k ≤ 1) (i : Fin r) :
    ((r : ℝ) / 2 + k * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.castSucc).toNNReal ≤ ((r : ℝ) / 2 + k * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ).toNNReal + 1 := by
  rw [core_arithmetic_le_lem_654]
  have e : k * (ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ + 1) = k * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ + k := by ring
  calc ((r : ℝ) / 2 + k * (ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ + 1)).toNNReal
      ≤ ((r : ℝ) / 2 + k * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ + 1).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
    _ ≤ ((r : ℝ) / 2 + k * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ).toNNReal + (1 : ℝ).toNNReal := Real.toNNReal_add_le
    _ = ((r : ℝ) / 2 + k * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i.succ).toNNReal + 1 := by rw [Real.toNNReal_one]

theorem core_arithmetic_le_lem_3626 (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : ConvexMeasureNs1216 p (a • coreArithmeticDef_1914 r b c) := by
  intro i j μ _
  simp only [Pi.smul_apply, smul_eq_mul, coreArithmeticDef_1914]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h' zero_le) le_rfl) zero_le

theorem core_arithmetic_le_lem_2306 (r : ℕ) (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ) (i : Fin r) (l : ℕ) (μ : ℝ) :
    (a • coreArithmeticDef_1914 r b c) i.castSucc l μ ≤ (a • coreArithmeticDef_1914 r b c) i.succ l μ + μ.toNNReal := by
  simp only [Pi.smul_apply, smul_eq_mul, coreArithmeticDef_1914]
  have e : ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) =
      ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1 := by
    have : r - (i : ℕ) = r - ((i : ℕ) + 1) + 1 := by have := i.2; omega
    exact_mod_cast this
  rw [e]
  rcases hb01 l μ with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    have h_le_hyp_14278 : a ≤ μ.toNNReal :=
      calc a = (a : ℝ).toNNReal := (Real.toNNReal_coe).symm
        _ ≤ μ.toNNReal := Real.toNNReal_le_toNNReal (hbs l μ (by rw [h1]; exact one_ne_zero))
    calc a * ((((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1) * 1 + c l μ)
        = a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + a := by ring
      _ ≤ a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + μ.toNNReal :=
        add_le_add le_rfl h_le_hyp_14278

theorem core_arithmetic_prop_lem_102 (r : ℕ) {n : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1) (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ) : IsConvexMeasureLePred148 p ((3 * a) • zmodDef_240 r a b c) := by
  have ha' : (0 : ℝ) < a := ha
  have hk : ∀ j μ, b j μ ≠ 0 → 0 ≤ 1 - 2 * μ / (3 * (a : ℝ)) ∧ 1 - 2 * μ / (3 * (a : ℝ)) ≤ 1 := by
    intro j μ coeff_ne_zero_of_val_lem
    obtain ⟨h1, h2⟩ := hbs j μ coeff_ne_zero_of_val_lem
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · have : 0 ≤ 2 * μ / (3 * (a : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
  have key : ∀ x y z w : ℝ≥0, 1 + x ≤ z → y ≤ w + 1 → x + y ≤ z + w := fun x y z w h1 h2 =>
    calc x + y ≤ x + (w + 1) := add_le_add le_rfl h2
      _ = (1 + x) + w := by ring
      _ ≤ z + w := add_le_add h1 le_rfl
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, zmodDef_240]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le
    rcases hb01 j μ with h0 | h1
    · rw [h0, mul_zero, mul_zero]
    · rw [h1, mul_one, mul_one]
      exact core_arithmetic_le_lem_5780 (hk j μ (by rw [h1]; exact one_ne_zero)).1 i
  · simp only [Pi.smul_apply, smul_eq_mul, zmodDef_240]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rcases hb01 (j + 1) μ with h0 | h1
    · rw [h0, mul_zero, add_zero]
      exact (le_add_self.trans (hcb j μ)).trans le_self_add
    · have hbj : b j μ = 1 := by
        rcases hb01 j μ with h | h
        · have := hb.2.2.1 j μ
          rw [h1, h] at this
          exact absurd this (by norm_num)
        · exact h
      have hc' := hcb j μ
      rw [hbj] at hc'
      rw [h1, hbj, mul_one, mul_one]
      exact key _ _ _ _ hc' (matrix_linear_le_lem_1804 (hk (j + 1) μ (by rw [h1]; exact one_ne_zero)).2 i)

theorem core_arithmetic_eq_lem_22696 (n r : ℕ) : IsConvexMeasureEqPred56 n (0 : AbsAbsStruct r) :=
  fun _ => ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem prime_eq_zero_lem_48 (r : ℕ) : ConvexMeasureNs1216 p (0 : AbsAbsStruct r) := fun _ _ _ _ => le_rfl

theorem core_arithmetic_eq_zero_of_prime_lem_8 [Fact p.Prime] (n : ℕ) {r : ℕ} (σ : AbsAbsStruct r) : primePrimeDef_12 p n 0 σ = 0 := by
  simp [primePrimeDef_12, primeSumPrimeDef, AnalyticZeroFree.Cone.matrixMatrixDef_4, AnalyticZeroFree.core_arithmetic_prop_lem_2, primeIntegralPrimeDef]

end ArtinDedekindLSeries.ArtinGaloisNs38.CoreArithmeticNs292

