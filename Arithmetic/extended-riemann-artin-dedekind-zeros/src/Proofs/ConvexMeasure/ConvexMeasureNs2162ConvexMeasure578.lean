module
public import Proofs.ConvexMeasure.CutOutInWeightMapConvexMeasure68
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1382ConvexMeasureEq
public import Proofs.CoreArithmetic.ConvexMeasureNs2162CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs24ArtinGaloisNs38Part3
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2162

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem convex_measure_prop_lem_578 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ} (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs982 y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

theorem log_le_lem_1026 {mvpolyPolyDef_184 S₁ δ : ℝ} (hr : ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ δ) (B P E : ℝ) (hP : 0 ≤ P) :
    ∃ S S₂ : ℝ, ConvexMeasureStruct30 S S₂ δ ∧ S₁ ≤ S₂ ∧ B ≤ S₂ ∧
      P * E + P * (S₂ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
  set S₂ : ℝ := max S₁ B with hS₂
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.prop_fld_2148
  have h1 : S₁ ≤ S₂ := le_max_left _ _
  have h_le_hyp_6050 : 1 ≤ S₂ := by linarith
  set A : ℝ := 10 ^ 10 * P * max E 0 + 2 * 10 ^ 10 * P * S₂ ^ 6 + S₂ ^ 4 + 10 ^ 6 with hA
  have h_step_hyp_4904 : 0 ≤ max E 0 := le_max_right _ _
  have h_le_hyp_6584 : 0 ≤ S₂ ^ 6 := by positivity
  have h_ne_zero_hyp_1314 : 0 ≤ P * max E 0 := mul_nonneg hP h_step_hyp_4904
  have h_step_hyp_36616 : 0 ≤ P * S₂ ^ 6 := mul_nonneg hP h_le_hyp_6584
  have h_le_hyp_15290 : (10 : ℝ) ^ 6 ≤ A := by rw [hA]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S₂) 4]
  have hA1 : 1 ≤ A := by linarith
  have val_fld_5760 : S₂ ^ 4 ≤ A := by rw [hA]; nlinarith
  have h_le_hyp_1212 : S₂ ≤ S₂ ^ 4 := by
    calc S₂ = S₂ ^ 1 := (pow_one _).symm
      _ ≤ S₂ ^ 4 := pow_le_pow_right₀ h_le_hyp_6050 (by norm_num)
  refine ⟨A ^ 2, S₂, ⟨?_, ?_, ?_, ?_, ?_, hr.prop_fld_2226, ?_⟩, h1, le_max_right _ _, ?_⟩
  · nlinarith
  · linarith
  · nlinarith
  · have : S₂ ^ 8 = (S₂ ^ 4) ^ 2 := by ring
    rw [this]
    exact pow_le_pow_left₀ (by positivity) val_fld_5760 2
  · calc 1 / S₂ ≤ 1 / S₁ := one_div_le_one_div_of_le (by linarith) h1
      _ ≤ δ := hr.prop_fld_1112
  · obtain ⟨ω, -, -, hω, -⟩ := AnalyticZeroFree.log_prime_sum_iff_lem_2 (x := max (10 ^ 6) ((A ^ 2) ^ 140)) (le_max_left _ _)
    exact ⟨ω, le_trans (le_max_right _ _) hω⟩
  · have h_log_le_hyp_1004 : Real.log A ≤ A := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < A)
      linarith
    have diff_on_diff_exists_lem_8 : Real.log (A ^ 2) ≤ 2 * A := by
      rw [Real.log_pow]; push_cast; linarith
    have h_log_le_hyp_998 : 0 ≤ Real.log (A ^ 2) := Real.log_nonneg (by nlinarith)
    have e1 : P * E ≤ P * max E 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hP
    have e2 : P * (S₂ ^ 6 * Real.log (A ^ 2)) ≤ (P * S₂ ^ 6) * (2 * A) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h_step_hyp_36616
    have matrix_linear_eq_lem_9940 : 10 ^ 10 * (P * max E 0) ≤ A := by rw [hA]; nlinarith
    have matrix_linear_eq_lem_662 : 2 * 10 ^ 10 * (P * S₂ ^ 6) ≤ A := by rw [hA]; nlinarith
    have matrix_linear_eq_lem_8308 : 10 ^ 10 * (P * max E 0) ≤ A ^ 2 := by nlinarith
    have core_arithmetic_eq_lem_18972 : 10 ^ 10 * ((P * S₂ ^ 6) * (2 * A)) ≤ A ^ 2 := by nlinarith
    nlinarith

theorem sum_le_lem_1260 (β : ℝ) (r : ℕ) : ∑ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ) ≤ 1 := by
    intro l
    have hρ : (0 : ℝ) < (convexMeasureDef_276 β r : ℝ) ∨ (convexMeasureDef_276 β r : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (convexMeasureDef_276 β r) with h | h
      · right; simp [h]
      · left; exact_mod_cast h
    unfold convexMeasureDef_380
    push_cast
    rcases hρ with hρ | hρ
    · rw [div_le_one hρ]
      have : (convexMeasureDef_68 β r - (l : ℕ) + r : ℕ) ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
      exact_mod_cast this
    · rw [hρ, div_zero]; norm_num
  calc ∑ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ) ≤ ∑ _l : Fin (convexMeasureDef_68 β r + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun l _ => h1 l
    _ = (convexMeasureDef_68 β r : ℝ) + 1 := by simp

theorem convex_measure_eq_zero_lem_92 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} (c : Γ) {p : w.A.M.F} (hm : p.integrable_integral_eq_of_tendsto_lem = 0)
    (hf : ConvexMeasureConeNs2 (fun _ : towerBound => c) p) : p = 0 := by
  have h1 : absDef_484 (fun _ : towerBound => c) p = p :=
    CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 hf (fun v _ => le_rfl) (convex_measure_eq_zero_lem_266 _).ge
  rw [convex_measure_iff_lem_194] at h1
  rw [← h1]
  exact (convex_measure_iff_lem_368 _).1 (convex_measure_mem_lem_406 w.A.prod hm)

theorem convex_measure_prop_of_log_sqrt_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    [IsEmpty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)}
    {R D o mvpolyPolyDef_184 S₁ h_step_hyp_30626 z submoduleAbsDef_18 : ℝ} (hy : WittSubspaceNs42 y R D o) (ho : 0 ≤ o) (h_eq_hyp_1778 : PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626)
    (h_step_hyp_38272 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ submoduleAbsDef_18)
    (v : Node2) : WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) v q' (artinGaloisDef_42 (β := β) y)) submoduleAbsDef_18 (200 * (Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626))) := by
  obtain ⟨X₀, -, -, h_step_hyp_40824, -⟩ := disjoint_exists_lem_62 (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have h_step_hyp_14068 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_step_hyp_40824
    exact PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 hu
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_eq_hyp_1778.prop_fld_2148
  have hδ : 0 ≤ h_step_hyp_30626 := le_trans (by positivity) h_eq_hyp_1778.prop_fld_1112
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hs : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) := Real.sqrt_nonneg _
  have hW : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have h_eq_hyp_2588 : R ≤ submoduleAbsDef_18 := by
    have e1 : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := mul_nonneg hs hL
    have e2 : R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ ≤
        200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (convexMeasureDef_68 β r + 1) := by
      have matrix_linear_eq_lem_9940 : 0 ≤ R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁ := by linarith
      have matrix_linear_eq_lem_662 : (1 : ℝ) ≤ 200 * ((convexMeasureDef_68 β r : ℝ) + 1) := by linarith
      nlinarith
    linarith
  have h_step_hyp_26980 : o ≤ 200 * (Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626)) := by
    have hn : 1 ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
    have e1 : o + h_step_hyp_30626 ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * (o + h_step_hyp_30626) := le_mul_of_one_le_left (by linarith) hn
    linarith
  have hy' := PolynomialRingsNs52.witt_subspace_prop_lem_1006 hy h_eq_hyp_2588 le_rfl h_step_hyp_26980
  have hy0 : y.Y X₀ = 0 := by
    have hX : X₀ = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := y.mean X₀ h_step_hyp_40824
    have hf := y.fix X₀ h_step_hyp_40824
    rw [hX] at hm hf ⊢
    exact convex_measure_eq_zero_lem_92 _ hm hf
  intro X hX
  have h_ne_zero_hyp_608 : (convex_measure_eq_lem_6218 (β := β) v q' (artinGaloisDef_42 (β := β) y)).Y X = 0 := by
    have h_card_eq_hyp_30 : X = fun _ => default := funext fun _ => Subsingleton.elim _ _
    have hm := (convex_measure_eq_lem_6218 (β := β) v q' (artinGaloisDef_42 (β := β) y)).mean X hX
    have hf := (convex_measure_eq_lem_6218 (β := β) v q' (artinGaloisDef_42 (β := β) y)).fix X hX
    rw [h_card_eq_hyp_30] at hm hf ⊢
    exact convex_measure_eq_zero_lem_92 _ hm hf
  obtain ⟨u, hu, hd⟩ := hy' X₀ h_step_hyp_40824
  refine ⟨u, hu.range, ?_⟩
  rw [h_ne_zero_hyp_608, ← hy0]
  exact hd

theorem convex_measure_prop_of_log_sqrt_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] [Nonempty Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)} {R D o mvpolyPolyDef_184 S₁ h_step_hyp_30626 z submoduleAbsDef_18 : ℝ}
    (hN : CombinatoricsGraphNs h η β r k₀) (hy : WittSubspaceNs42 y R D o) (ho : 0 ≤ o) (h_eq_hyp_1778 : PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626)
    (hz : Real.log q ≤ z) (matrix_linear_eq_lem_13028 : 1 ≤ z)
    (hS : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ S₁)
    (h_step_hyp_38272 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ submoduleAbsDef_18)
    (i : Fin 3) : WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) y)) submoduleAbsDef_18
      (200 * (Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626))) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have h_prod_ne_zero_hyp_6 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hρ : ((convexMeasureDef_276 β r : ℕ) : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by rw [hρ]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := h_eq_hyp_1778.prop_fld_2148
  have h_le_hyp_12680 : 0 < S₁ := by linarith
  have hδ : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) h_eq_hyp_1778.prop_fld_1112
  have hδ1 : h_step_hyp_30626 ≤ 1 := h_eq_hyp_1778.prop_fld_2226
  have h_le_hyp_6056 : 1 ≤ h_step_hyp_30626 * S₁ := by
    have := h_eq_hyp_1778.prop_fld_1112
    rw [div_le_iff₀ h_le_hyp_12680] at this
    linarith
  have val_fld_5668 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_le_hyp_12680]
    have := Real.exp_one_lt_d9
    linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by
    have : 0 < Fintype.card (Φ × Fin (r + 1)) := Fintype.card_pos
    exact_mod_cast this
  obtain ⟨X₀, -, -, h_step_hyp_40824, -⟩ := disjoint_exists_lem_62 (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have h_step_hyp_14068 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_step_hyp_40824
    exact PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 hu
  have h_card_hyp_8 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (convexMeasureDef_68 β r + 1)), Fintype.card_fin]; push_cast; ring
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℝ, M = (Fintype.card (Φ × Fin (r + 1)) : ℝ) := ⟨_, rfl⟩
  rw [← h_step_hyp_22732] at hS h_step_hyp_38272 hM1 h_card_hyp_8
  obtain ⟨s, h_step_hyp_2560⟩ : ∃ s : ℝ, s = Real.sqrt (M * z) := ⟨_, rfl⟩
  rw [← h_step_hyp_2560] at hS h_step_hyp_38272
  have det_eq_lem_132 : s ^ 2 = M * z := by rw [h_step_hyp_2560]; exact Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := by rw [h_step_hyp_2560]; exact Real.sqrt_nonneg _
  obtain ⟨σ, h_step_hyp_62168⟩ : ∃ σ : ℝ, σ = Real.sqrt (M * ((convexMeasureDef_68 β r : ℝ) + 1) * z) := ⟨_, rfl⟩
  have h_le_hyp_11002 : 1 ≤ M * ((convexMeasureDef_68 β r : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hM1 (by linarith)
  have hσ2 : σ ^ 2 = M * ((convexMeasureDef_68 β r : ℝ) + 1) * z := by rw [h_step_hyp_62168]; exact Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ σ := by rw [h_step_hyp_62168, Real.one_le_sqrt]; exact one_le_mul_of_one_le_of_one_le h_le_hyp_11002 matrix_linear_eq_lem_13028
  have h_ne_zero_hyp_1246 : σ ≤ s * ((convexMeasureDef_68 β r : ℝ) + 1) := by
    have h_ne_zero_hyp_434 : 0 ≤ M * z := by positivity
    have e1 : σ ^ 2 ≤ (s * ((convexMeasureDef_68 β r : ℝ) + 1)) ^ 2 := by
      rw [hσ2, mul_pow, det_eq_lem_132]
      have e2 : ((convexMeasureDef_68 β r : ℝ) + 1) ≤ ((convexMeasureDef_68 β r : ℝ) + 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left e2 h_ne_zero_hyp_434
      linarith
    have h_le_hyp_11494 : 0 ≤ σ := by linarith
    have matrix_linear_exists_lem_1318 : 0 ≤ s * ((convexMeasureDef_68 β r : ℝ) + 1) := by positivity
    nlinarith
  have h_le_hyp_12656 : s * ((convexMeasureDef_68 β r : ℝ) + 1) ≤ S₁ := by
    have e0 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0 val_fld_5668
    have e : s * ((convexMeasureDef_68 β r : ℝ) + 1) ≤ 200 * (R + 1 + s * Real.log S₁) * ((convexMeasureDef_68 β r : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_log_height_hyp_40 : σ ≤ S₁ := le_trans h_ne_zero_hyp_1246 h_le_hyp_12656
  have h_step_hyp_7750 : 0 ≤ Real.log (σ / h_step_hyp_30626) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hℓ : Real.log (σ / h_step_hyp_30626) ≤ 2 * Real.log S₁ := by
    have h1 : σ / h_step_hyp_30626 ≤ S₁ ^ 2 := by
      rw [div_le_iff₀ hδ]
      have e : S₁ ≤ S₁ * (h_step_hyp_30626 * S₁) := le_mul_of_one_le_right h_le_hyp_12680.le h_le_hyp_6056
      have e' : S₁ * (h_step_hyp_30626 * S₁) = S₁ ^ 2 * h_step_hyp_30626 := by ring
      linarith
    calc Real.log (σ / h_step_hyp_30626) ≤ Real.log (S₁ ^ 2) := Real.log_le_log (div_pos (by linarith) hδ) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_pow]; push_cast; ring
  obtain ⟨S, S₂, h_le_hyp_668, -, h_step_hyp_38722, h_eq_hyp_7622⟩ := log_le_lem_1026 h_eq_hyp_1778
    ((convexMeasureDef_276 β r : ℝ) * (((convexMeasureDef_68 β r : ℝ) + 1) * (R + 1)) + 1 +
      20 * ((convexMeasureDef_276 β r : ℝ) + 1) * σ * (1 + Real.log (σ / h_step_hyp_30626)) + convexMeasureDef_68 β r + 2 + convexMeasureDef_276 β r + σ)
    (((convexMeasureDef_276 β r : ℝ) + 1) * ((convexMeasureDef_68 β r : ℝ) + 1 + 1) * ((convexMeasureDef_68 β r : ℝ) + 4)) (max D 0) (by positivity)
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944⟩ := core_arithmetic_le_lem_1716 hρ hr1 h_prod_ne_zero_hyp_6 h_step_hyp_14068 hδ1 hσ1 h_step_hyp_7750 h_step_hyp_38722
  have hS0 : 0 ≤ S := by have := h_le_hyp_668.prop_fld_1016; linarith
  have h_le_hyp_7416 : 0 ≤ S₂ ^ 6 := by have := h_le_hyp_668.prop_fld_2148; positivity
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by have := h_le_hyp_668.prop_fld_1016; linarith)
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_le_lem_1742 (a := S₂ ^ 6) (b := Real.log S) h_le_hyp_10326 h_prod_ne_zero_hyp_6 (le_max_left D 0)
    (le_max_right D 0) h_le_hyp_7416 h_log_hyp_372 hS0 h_eq_hyp_7622
  have h1 := ConvexMeasureNs1382.convex_measure_prop_of_log_lem_60 (β := β) h_le_hyp_668 f1 g1 hy
  have hsum := sum_le_lem_1260 β r
  have h_step_hyp_1454 : 0 ≤ ∑ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ) :=
    Finset.sum_nonneg fun l _ => NNReal.coe_nonneg _
  have h_mem_hyp_2902 : (∑ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ)) * D + ((convexMeasureDef_68 β r : ℝ) + 1) * S₂ ^ 6 * Real.log S ≤
      ((convexMeasureDef_68 β r : ℝ) + 1) * max D 0 + ((convexMeasureDef_68 β r : ℝ) + 1) * S₂ ^ 6 * Real.log S := by
    have : (∑ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ)) * D ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * max D 0 :=
      calc (∑ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ)) * D
          ≤ (∑ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ)) * max D 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) h_step_hyp_1454
        _ ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * max D 0 := mul_le_mul_of_nonneg_right hsum (le_max_right _ _)
    linarith
  have h_eq_hyp_8490 := PolynomialRingsNs52.witt_subspace_prop_lem_1006 h1 le_rfl h_mem_hyp_2902 le_rfl
  have h2 := PolynomialRingsNs52.convex_measure_prop_of_zmod_lem_308 h_le_hyp_668 (convexMeasureDef_276 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact linear_recurrence_eq_lem_228) f2 g2 h_eq_hyp_8490
  simp only [NNReal.coe_natCast] at h2
  have hH : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2, h_card_hyp_8]
    have polynomial_rings_eq_lem_1442 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ M * ((convexMeasureDef_68 β r : ℝ) + 1))
    linarith
  have h3 := CoreArithmeticNs32.log_card_le_lem_26 (Φ := Φ × Fin (r + 1)) (r := convexMeasureDef_68 β r) (q := fun _ => q) (q' := fun _ => q')
    h_le_hyp_668 (some (primeDef_168 i)) (2 * r : ℝ≥0) (by push_cast; exact linear_recurrence_eq_lem_836) hσ1 linear_recurrence_eq_lem_360 hH
    (by push_cast; linarith [linear_recurrence_iff_lem_14]) (by linarith [coreArithmeticDef_2204]) h2
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] at h3
  have h4 := PolynomialRingsNs52.convex_measure_prop_of_zmod_lem_308 h_le_hyp_668 ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact matrix_linear_eq_zero_lem_944)
    (by linarith [linear_recurrence_iff_lem_14]) (by linarith [coreArithmeticDef_2204]) h3
  have h5 := PolynomialRingsNs52.witt_subspace_prop_lem_1006 h4 (R' := submoduleAbsDef_18) (D' := _) (o' := 200 * (Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626)))
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact core_arithmetic_le_lem_1250 h_prod_ne_zero_hyp_6 hr1 h_step_hyp_14068 hδ1 hσ1 h_ne_zero_hyp_1246 h_step_hyp_7750 hℓ val_fld_5668 hs0 h_step_hyp_38272)
    le_rfl
    (by
      rw [NNReal.coe_inv, NNReal.coe_natCast, hρ]
      exact sqrt_le_lem_214 h_prod_ne_zero_hyp_6 hr1 ho hδ.le)
  exact convex_measure_prop_lem_578 h5

theorem log_sqrt_card_le_lem_18 : ∃ C : ℝ, 0 < C ∧ ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q q' : ℕ} [NeZero q] [NeZero q'] {k₀ : ℤ}
    {y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)} {R D o mvpolyPolyDef_184 S₁ h_step_hyp_30626 z submoduleAbsDef_18 : ℝ},
    CombinatoricsGraphNs h η β r k₀ → WittSubspaceNs42 y R D o → 0 ≤ o → PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626 → Real.log q ≤ z → 1 ≤ z →
    C * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ S₁ →
    convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10 →
    C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ submoduleAbsDef_18 →
    ∀ i : Fin 3, WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) y)) submoduleAbsDef_18
      (C * (Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626))) := by
  refine ⟨200, by norm_num, ?_⟩
  intro w h η β r Φ _ _ q q' _ _ k₀ y R D o mvpolyPolyDef_184 S₁ h_step_hyp_30626 z submoduleAbsDef_18 hN hy ho h_eq_hyp_1778 hz matrix_linear_eq_lem_13028 hS _ h_step_hyp_38272 i
  obtain ⟨X₀, -, -, h_step_hyp_40824, -⟩ := disjoint_exists_lem_62 (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have h_step_hyp_14068 : 0 ≤ R := by
    obtain ⟨u, hu, -⟩ := hy X₀ h_step_hyp_40824
    exact PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 hu
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have h_prod_ne_zero_hyp_6 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hρ : ((convexMeasureDef_276 β r : ℕ) : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by rw [hρ]; linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [h_eq_hyp_1778.prop_fld_2148])
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) ≤
      Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) := Real.sqrt_le_sqrt (by linarith)
  have hS0 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (convexMeasureDef_68 β r + 1) ≤ S₁ :=
    core_arithmetic_le_lem_214 h_le_hyp_10326 hsq (Real.sqrt_nonneg _) hL h_step_hyp_14068 h_prod_ne_zero_hyp_6 hS
  have h_le_hyp_5856 : 200 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (convexMeasureDef_68 β r + 1) ≤ submoduleAbsDef_18 :=
    core_arithmetic_le_lem_214 (ρ := 1) le_rfl hsq (Real.sqrt_nonneg _) hL h_step_hyp_14068 h_prod_ne_zero_hyp_6 (by linarith [h_step_hyp_38272])
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · exact convex_measure_prop_of_log_sqrt_lem hy ho h_eq_hyp_1778 h_le_hyp_5856 _
  · exact convex_measure_prop_of_log_sqrt_lem_6 hN hy ho h_eq_hyp_1778 hz matrix_linear_eq_lem_13028 hS0 h_le_hyp_5856 i

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2162
