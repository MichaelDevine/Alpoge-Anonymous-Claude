module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CombinatoricsGraph.FilterTensorLiouville92

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

private theorem log_le_lem_974 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Real.log Θ ≤ Θ / 5 := by
  have h := Real.log_le_rpow_div (x := Θ) (ε := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ Θ by linarith)
  have h_step_hyp_48100 : (10 : ℝ) ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hΘ
  nlinarith

private theorem log_exp_le_lem_26 {Θ : ℝ} {C κ m N : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hm : 1 ≤ m)
    (hΘ : 100 ≤ Θ) (h_step_hyp_40896 : (C : ℝ) ≤ Θ) (h_le_hyp_4042 : (κ : ℝ) ≤ Θ) (h_le_hyp_6188 : (m : ℝ) ≤ Θ)
    (h_step_hyp_6686 : Real.log N ≤ Θ) :
    Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 := by
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast hN
  have val_fld_5610 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_card_le_hyp_188 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_le_hyp_2576 hm1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have h_log_hyp_572 : Real.log C ≤ Real.log Θ := Real.log_le_log (by linarith) h_step_hyp_40896
  have h_log_hyp_576 : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
    have h2 : Real.log ((κ : ℝ) * m) ≤ Real.log (Θ ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have h1 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
    mul_le_mul h_le_hyp_6188 h_log_hyp_572 (Real.log_nonneg val_fld_5610) (by linarith)
  have h2 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) :=
    mul_le_mul h_step_hyp_40896 h_log_hyp_576 (Real.log_nonneg h_card_le_hyp_188) (by linarith)
  have h5 := log_le_lem_974 hΘ
  have core_arithmetic_eq_lem_23628 : Θ * Real.log Θ ≤ Θ * (Θ / 5) := mul_le_mul_of_nonneg_left h5 (by linarith)
  nlinarith

private theorem abs_le_lem_1236 {κ m : ℕ} {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {h_step_hyp_31594 : ℝ}
    (supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ h_step_hyp_31594) :
    ∀ z ∈ convexMeasureDef_156 E, ∀ α, |((z α : ℤ) : ℝ)| ≤ h_step_hyp_31594 := by
  intro z hz α
  simp only [convexMeasureDef_156, Finset.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact supp_coeff_le_of_mvpoly_poly_lem_80 a ha α.1 α.2

private theorem inj_prop_lem_232 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) :
    Function.Injective (convexMeasureDef_790 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

theorem log_exp_inj_le_lem : ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ (Θ : ℝ) (κ m N : ℕ) [NeZero N], 1 ≤ κ → 1 ≤ m →
    100 ≤ Θ → (C : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → Real.log N ≤ Θ →
    ∃ E : Finset (Fin κ → Fin (m + 1) → ℤ), (convexMeasureDef_156 E).Nonempty ∧
      Function.Injective (convexMeasureDef_790 (convexMeasureDef_156 E) N) ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) ∧
      (∀ x α, |(convexMeasureDef_790 (convexMeasureDef_156 E) N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ∧
      Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 ∧
      (∑ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin m,
          PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              wittSubspaceDef_30 v (zmodDef_386 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (ArtinGaloisNs2082 m : ℝ) * artinGaloisDef_1432 + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) := by
  obtain ⟨CoreArithmeticNs3844, h_step_hyp_19214, hreg⟩ := tensorLiouvilleDef_92
  refine ⟨⌈8 * CoreArithmeticNs3844⌉₊, ?_⟩
  intro C hC Θ κ m N _ hκ hm hΘ h_step_hyp_40896 h_le_hyp_4042 h_le_hyp_6188 h_step_hyp_6686
  obtain ⟨E, h_step_hyp_31594, coeff_ne_zero_of_val_lem, hRb, supp_coeff_le_of_mvpoly_poly_lem_80, hH⟩ := hreg m κ hκ
  have h_step_hyp_4288 : 8 * CoreArithmeticNs3844 ≤ (C : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hC)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have val_fld_5610 : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ C by linarith)
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_card_le_hyp_188 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_le_hyp_2576 hm1
  have diff_on_diff_exists_lem_8 := log_exp_le_lem_26 (N := N) (by exact_mod_cast hN1) val_fld_5610 hκ hm hΘ h_step_hyp_40896 h_le_hyp_4042 h_le_hyp_6188 h_step_hyp_6686
  have h_le_hyp_2662 : 0 ≤ h_step_hyp_31594 := by
    obtain ⟨y, hy⟩ := coeff_ne_zero_of_val_lem
    exact (abs_nonneg _).trans (supp_coeff_le_of_mvpoly_poly_lem_80 y hy ⟨0, hκ⟩ 0)
  have hsq : (((m + 1) * κ : ℕ) : ℝ) ^ 2 ≤ 4 * ((κ : ℝ) * m) ^ 2 := by
    push_cast
    have h1 : ((m : ℝ) + 1) * κ ≤ 2 * ((κ : ℝ) * m) := by nlinarith
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * κ := by positivity
    calc (((m : ℝ) + 1) * κ) ^ 2 ≤ (2 * ((κ : ℝ) * m)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 4 * ((κ : ℝ) * m) ^ 2 := by ring
  have prop_fld_2190 : 8 * CoreArithmeticNs3844 ^ m ≤ (C : ℝ) ^ m := by
    have h_dvd_hyp_98 : (8 : ℝ) ≤ 8 ^ m := by
      calc (8 : ℝ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hm
    calc 8 * CoreArithmeticNs3844 ^ m ≤ 8 ^ m * CoreArithmeticNs3844 ^ m :=
          mul_le_mul_of_nonneg_right h_dvd_hyp_98 (by positivity)
      _ = (8 * CoreArithmeticNs3844) ^ m := (mul_pow _ _ _).symm
      _ ≤ (C : ℝ) ^ m := pow_le_pow_left₀ (by positivity) h_step_hyp_4288 m
  have val_fld_1540 : 2 ≤ C := by exact_mod_cast (show (2 : ℝ) ≤ C by linarith)
  have h_le_hyp_5472 : ((κ : ℝ) * m) ^ 2 ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ h_card_le_hyp_188 val_fld_1540
  have hX1 : 1 ≤ ((κ : ℝ) * m) ^ 2 * CoreArithmeticNs3844 ^ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_card_le_hyp_188) (one_le_pow₀ h_step_hyp_19214)
  have h_le_hyp_8062 : h_step_hyp_31594 ≤ 4 * ((κ : ℝ) * m) ^ 2 * CoreArithmeticNs3844 ^ m :=
    hRb.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
  have h_le_hyp_10672 : h_step_hyp_31594 + 1 ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C :=
    calc h_step_hyp_31594 + 1 ≤ ((κ : ℝ) * m) ^ 2 * (8 * CoreArithmeticNs3844 ^ m) := by nlinarith
      _ ≤ ((κ : ℝ) * m) ^ C * (C : ℝ) ^ m := mul_le_mul h_le_hyp_5472     prop_fld_2190 (by positivity) (by positivity)
      _ = (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := mul_comm _ _
  have h_supp_finite_hyp : 1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul hN1 h1 (by norm_num) (by linarith)
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring
  have h_le_hyp_1308 : h_step_hyp_31594 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) :=
      le_mul_of_one_le_left (by positivity) hN1
    rw [← mul_assoc] at h1
    linarith
  refine ⟨E, coeff_ne_zero_of_val_lem.map, inj_prop_lem_232 _, ?_, ?_, h_supp_finite_hyp, diff_on_diff_exists_lem_8, hH N⟩
  · intro y hy k l
    calc |((y k l : ℤ) : ℝ)| ≤ h_step_hyp_31594 := supp_coeff_le_of_mvpoly_poly_lem_80 y hy k l
      _ ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := h_le_hyp_1308
      _ = Real.exp (Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Θ ^ 2) := Real.exp_le_exp.mpr diff_on_diff_exists_lem_8
  · intro x α
    have hz := abs_le_lem_1236 supp_coeff_le_of_mvpoly_poly_lem_80 x.1.1 x.1.2 α
    have abs_sum_le_lem_246 : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := by positivity
    have h_card_hyp_180 : ((x.2 α).val : ℝ) < N := by exact_mod_cast ZMod.val_lt (x.2 α)
    have hT : (convexMeasureDef_790 (convexMeasureDef_156 E) N x α : ℝ) = (N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ) := by
      simp [convexMeasureDef_790]
    rw [hT]
    have val_fld_4070 : (0 : ℝ) ≤ N := by linarith
    calc |(N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ)|
        ≤ |(N : ℝ) * (x.1.1 α : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
      _ = (N : ℝ) * |(x.1.1 α : ℝ)| + ((x.2 α).val : ℝ) := by
          rw [abs_mul, abs_of_nonneg val_fld_4070, abs_of_nonneg abs_sum_le_lem_246]
      _ ≤ (N : ℝ) * h_step_hyp_31594 + N := by nlinarith
      _ = (N : ℝ) * (h_step_hyp_31594 + 1) := by ring
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul_of_nonneg_left h_le_hyp_10672 val_fld_4070
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring

end ArtinDedekindLSeries.Filter
