module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.BelowConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.CombinatoricsGraphNs390

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter


private theorem abs_le_lem_1446 {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (IsConvexMeasureExistsPred82 : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |sumDef_528 a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have h_abs_hyp_36 : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (IsConvexMeasureExistsPred82 j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : sumDef_528 a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => h_abs_hyp_36 j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem abs_le_lem_1600 {Φ : Type} {m : ℕ} (v : Node2) (core_arithmetic_eq_lem_15176 : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) (F₀ : ℤ) (hF₀ : 0 ≤ F₀) (hx : ∀ α, |x α| ≤ F₀)
    (p : Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) :
    |IsConvexMeasureLePred98 v i x p| ≤ (m + 1) * 4 ^ m * F₀ := by
  rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
  · exact abs_le_lem_1446 (-1) (by norm_num) _ F₀ (fun j => hx _) _
  · exact abs_le_lem_1446 (-2) (by norm_num) _ F₀ (fun j => hx _) _
  · have h1 : F₀ ≤ (m + 1) * 4 ^ m * F₀ := by
      have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    exact (hx _).trans h1

private theorem log_le_of_abs_lem_22 {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {IsMatrixLinearNePred4 : ℝ} (h1 : 1 ≤ IsMatrixLinearNePred4)
    (hR : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (v : Node2) (core_arithmetic_eq_lem_15176 : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (X : towerBound → MatrixLinearNs2330 𝓔 N) (hX : MatrixLinearNs1134 X) :
    H (fun o => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N (X o))) ≤
      Real.log 2 + κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * IsMatrixLinearNePred4)) := by
  classical
  set F₀ : ℤ := ⌊IsMatrixLinearNePred4⌋ with h_step_hyp_6760
  have h_le_hyp_1934 : 1 ≤ F₀ := Int.le_floor.mpr (by simpa using h1)
  have h_le_hyp_546 : (F₀ : ℝ) ≤ IsMatrixLinearNePred4 := Int.floor_le IsMatrixLinearNePred4
  have hx : ∀ x α, |convexMeasureDef_790 𝓔 N x α| ≤ F₀ := fun x α =>
    Int.le_floor.mpr (by rw [Int.cast_abs]; exact hR x α)
  set F : ℤ := (m + 1) * 4 ^ m * F₀ with h_step_hyp_33128
  have hmem : ∀ x p, IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N x) p ∈ Finset.Icc (-F) F := by
    intro x p
    have h := abs_le_lem_1600 v core_arithmetic_eq_lem_15176 i (convexMeasureDef_790 𝓔 N x) F₀ (by omega) (hx x) p
    rw [abs_le] at h
    exact Finset.mem_Icc.mpr h
  let g : MatrixLinearNs2330 𝓔 N → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) :=
    fun x p => ⟨IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N x) p, hmem x p⟩
  have h_step_hyp_52250 : Loc (fun o => g (X o)) := Loc.comp hX.1 g
  have h_eq_hyp_9734 : H (fun o => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N (X o))) ≤ H (fun o => g (X o)) := by
    refine log_card_sum_le_lem_82 h_step_hyp_52250 fun ω ω' h => ?_
    funext p
    have := congrArg Subtype.val (congrFun h p)
    simpa [g] using this
  have val_fld_1424 : 1 ≤ F := by
    have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have h_card_eq_hyp_50 : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring
  have h_card_eq_hyp_14 : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by exact_mod_cast h_card_eq_hyp_50
  have hdom : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) ≤ κ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) =
      (Finset.Icc (-F) F).card ^ Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) := by
    rw [Fintype.card_fun, Fintype.card_coe]
  have h_step_hyp_46990 : (F : ℝ) ≤ (m + 1) * 4 ^ m * IsMatrixLinearNePred4 := by
    rw [h_step_hyp_33128]; push_cast
    exact mul_le_mul_of_nonneg_left h_le_hyp_546 (by positivity)
  have h_step_hyp_46778 : (1 : ℝ) ≤ F := by exact_mod_cast val_fld_1424
  have hle : 2 * (F : ℝ) + 1 ≤ 3 * ((m + 1) * 4 ^ m * IsMatrixLinearNePred4) := by linarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (2 * (F : ℝ) + 1) := Real.log_nonneg (by linarith)
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by linarith) hle
  have h_card_le_hyp_120 : (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) ≤ κ * (m + 1) := by
    exact_mod_cast hdom
  have hlc : Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) ≤
      κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * IsMatrixLinearNePred4)) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, h_card_eq_hyp_14]
    calc (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) * Real.log (2 * (F : ℝ) + 1)
        ≤ (κ * (m + 1)) * Real.log (2 * (F : ℝ) + 1) := mul_le_mul_of_nonneg_right h_card_le_hyp_120 h_ne_zero_hyp_608
      _ ≤ κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * IsMatrixLinearNePred4)) :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
  have hc0 : 0 ≤ Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, h_card_eq_hyp_14]
    positivity
  have h_step_hyp_30140 := log_card_ne_lem_2 h_step_hyp_52250 (fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have polynomial_rings_eq_lem_1442 := CombinatoricsGraphNs104.convex_measure_le_lem_3616 (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have polynomial_rings_eq_lem_774 := CombinatoricsGraphNs104.convex_measure_le_lem_142 (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hb := Real.binEntropy_le_log_two (p := card_abs_prod_le_lem (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
  have hqc := mul_le_of_le_one_left hc0 polynomial_rings_eq_lem_774
  linarith

theorem combinatorics_graph_eq_of_log_abs_lem : ∃ C : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (Θ IsMatrixLinearNePred4 : ℝ),
    100 ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ o : ℝ, 0 < o → o ≤ 1 → ∀ R : ℝ, Θ ^ C * (1 + Real.log o⁻¹) ≤ R →
    ∀ v : Node2, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) R o := by
  refine ⟨8, ?_⟩
  intro w κ m N _ 𝓔 Θ IsMatrixLinearNePred4 hΘ h_le_hyp_4042 h_le_hyp_6188 h_abs_hyp_42 h_step_hyp_37910 o ho h_le_hyp_1830 R hR v core_arithmetic_eq_lem_15176
  set h_step_hyp_57656 : ℝ := max IsMatrixLinearNePred4 1 with h_abs_hyp_104
  have h1 : 1 ≤ h_step_hyp_57656 := le_max_right _ _
  have hR' : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ h_step_hyp_57656 := fun x α => (h_abs_hyp_42 x α).trans (le_max_left _ _)
  have h_log_hyp_218 : Real.log h_step_hyp_57656 ≤ Θ ^ 2 := by
    rcases le_total IsMatrixLinearNePred4 1 with h | h
    · rw [h_abs_hyp_104, max_eq_right h, Real.log_one]; positivity
    · rw [h_abs_hyp_104, max_eq_left h]; exact h_step_hyp_37910
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  set σ : ℝ := 3 * Θ ^ 2 with h_step_hyp_62168
  have hσ : 1 ≤ σ := by nlinarith
  have hL : Real.log (3 * ((m + 1) * 4 ^ m * h_step_hyp_57656)) ≤ 2 * Θ ^ 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have a1 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log ((m : ℝ) + 1) ≤ (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have a3 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have polynomial_rings_le_lem_1128 : (m : ℝ) * Real.log 4 ≤ m * 3 := mul_le_mul_of_nonneg_left (by linarith) hm0
    nlinarith
  have h_le_hyp_4022 : 0 ≤ Real.log (3 * ((m + 1) * 4 ^ m * h_step_hyp_57656)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have hH : ∀ X : towerBound → MatrixLinearNs2330 𝓔 N, MatrixLinearNs1134 X → ∀ i < m,
      H (fun o => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N (X o))) ≤ σ ^ 2 := by
    intro X hX i _
    refine (log_le_of_abs_lem_22 h1 hR' v core_arithmetic_eq_lem_15176 i X hX).trans ?_
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_le_hyp_4042 (by linarith) (by positivity) (by linarith)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * h_step_hyp_57656)) ≤ Θ * (Θ + 1) * (2 * Θ ^ 2) :=
      mul_le_mul e1 hL h_le_hyp_4022 (by positivity)
    have sqrtNormIntegralDef : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have matrix_linear_eq_lem_9940 : Θ * (Θ + 1) * (2 * Θ ^ 2) + 1 ≤ σ ^ 2 := by
      rw [h_step_hyp_62168]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    linarith
  set δ : ℝ := o / (4 * (m + 1)) with h_step_hyp_59250
  have hδ : 0 < δ := by positivity
  have h_step_hyp_14932 : δ * (4 * (m + 1)) = o := by rw [h_step_hyp_59250]; field_simp
  have hδ₁ : δ ≤ 1 := by nlinarith
  have h := ArtinDedekindLSeries.Below.combinatorics_graph_eq_of_log_abs_lem (w := w) v (convexMeasureDef_790 𝓔 N) (mvpolyPolyDef_574 v) hσ hδ hδ₁ hH
  have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mvpolyPolyDef_574]
  have h_le_hyp_15326 : (0 : ℝ) ≤ ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) := (mvpolyPolyDef_574 v).2
  have h_sum_hyp_8 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * δ) ≤ o := by
    have : (m : ℝ) * δ ≤ o / 4 := by nlinarith
    have h0 : 0 ≤ (m : ℝ) * δ := by positivity
    nlinarith
  have h_log_le_hyp_664 : 0 ≤ Real.log o⁻¹ := Real.log_nonneg (one_le_inv₀ ho |>.mpr h_le_hyp_1830)
  have h_step_hyp_30130 : Real.log (σ / δ) = Real.log σ + Real.log (4 * (m + 1)) + Real.log o⁻¹ := by
    have : σ / δ = σ * (4 * (m + 1)) * o⁻¹ := by rw [h_step_hyp_59250]; field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have h_step_hyp_22640 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_lt_hyp_74 : Real.log (4 * ((m : ℝ) + 1)) ≤ 4 * (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_log_le_hyp_160 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_log_le_hyp_830 : 0 ≤ Real.log (4 * ((m : ℝ) + 1)) := Real.log_nonneg (by linarith)
  have h_ne_zero_hyp_1368 : 0 ≤ 1 + Real.log (σ / δ) := by rw [h_step_hyp_30130]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 4 * Θ ^ 2 * (1 + Real.log o⁻¹) := by
    rw [h_step_hyp_30130]; rw [h_step_hyp_62168] at h_step_hyp_22640
    have : (1 : ℝ) ≤ 4 * Θ ^ 2 := by nlinarith
    nlinarith
  have hrange : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ R := by
    have linear_recurrence_eq_lem_486 : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have linear_recurrence_eq_lem_500 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹))) :=
      mul_le_mul h_le_hyp_6188 linear_recurrence_eq_lem_486 (by positivity) (by linarith)
    have linear_recurrence_eq_lem_320 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) :=
      mul_le_mul h_step_hyp_22396 linear_recurrence_eq_lem_500 (by positivity) (by norm_num)
    have linear_recurrence_eq_lem_844 : 4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) = 960 * Θ ^ 5 * (1 + Real.log o⁻¹) := by
      rw [h_step_hyp_62168]; ring
    have linear_recurrence_eq_lem_372 : 960 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (960 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 960 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have core_arithmetic_le_of_matrix_zmod_lem : 960 * Θ ^ 5 * (1 + Real.log o⁻¹) ≤ Θ ^ 8 * (1 + Real.log o⁻¹) :=
      mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_372 (by positivity)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, ConvexMeasureExactNs.mono hu hrange, hd.trans h_sum_hyp_8⟩

end ArtinDedekindLSeries.Filter.CombinatoricsGraphNs390
