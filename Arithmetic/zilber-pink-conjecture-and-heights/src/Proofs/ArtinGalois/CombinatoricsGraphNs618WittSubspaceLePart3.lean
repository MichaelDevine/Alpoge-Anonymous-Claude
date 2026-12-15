module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart64
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1464
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

theorem witt_subspace_le_of_matrix_zmod_lem (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) (hc₁ : 100 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k)
    {X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364} (hX : MatrixLinearNs1134 fun o i => X i o) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ B₁ ≤ (D.N * D.val_fld_3164.T) ^ (c₁ + 2) ∧ 0 ≤ B₂ ∧ B₂ ≤ (D.N * D.val_fld_3164.T) ^ (c₁ + 2) ∧
      w.ConvexMeasureNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)) (D.val_fld_3164.T ^ (c₁ + 110)) B₁
        (D.val_fld_3164.T ^ 20)⁻¹ ∧
      w.ConvexMeasureNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o)) (D.val_fld_3164.T ^ (c₁ + 110)) B₁
        (D.val_fld_3164.T ^ 20)⁻¹ ∧
      w.ConvexMeasureNs14 ((⌈D.val_fld_3164.T ^ 10⌉₊ : ℝ).toNNReal • D.IsCoeffExistsPred14 X) (D.val_fld_3164.T ^ (c₁ + 110)) B₂ (D.val_fld_3164.T ^ 20)⁻¹ := by
  set T := D.sc.T with h_step_hyp_60652
  set S := D.val_fld_3164.T with h_step_hyp_43226
  have val_fld_6406 : (2 : ℝ) ≤ T := le_trans (by exact_mod_cast D.q₀.2.two_le) D.prop_fld_2394
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have hST : S = T ^ k := D.val_fld_4912.2.2.2.2.1
  have core_arithmetic_eq_lem_1694 : 2 ≤ k := by omega
  have hTS : T ^ 2 ≤ S := hST ▸ pow_le_pow_right₀ val_fld_5822 core_arithmetic_eq_lem_1694
  have h_le_hyp_13252 : T ≤ S := le_trans (le_self_pow₀ val_fld_5822 (by norm_num)) hTS
  have h_le_hyp_2956 : (64 : ℝ) ≤ S := by
    rw [hST]
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) val_fld_6406 6
      _ ≤ T ^ k := pow_le_pow_right₀ val_fld_5822 (by omega)
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.convex_measure_le_lem_744
  have h_le_hyp_12420 : (D.N : ℝ) ≤ S := by
    have h1 : D.sc'.T ^ c₁ = T ^ (20 * c₁) := by rw [D.inner'.2.2.2.2.1, ← pow_mul]
    have h2 : T ^ (20 * c₁) + 1 ≤ T ^ (20 * c₁ + 1) := by
      have h3 : (1 : ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ val_fld_5822
      rw [pow_succ]; nlinarith
    calc (D.N : ℝ) ≤ D.sc'.T ^ c₁ + 1 := D.exp_le_lem_612
      _ = T ^ (20 * c₁) + 1 := by rw [h1]
      _ ≤ T ^ (20 * c₁ + 1) := h2
      _ ≤ S := hST ▸ pow_le_pow_right₀ val_fld_5822 (by omega)
  have prop_fld_2202 : w.artinGaloisDef_1328 ≤ S := by
    have h_lt_hyp_1864 : w.artinGaloisDef_1328 ^ 10 ≤ T := D.exp_eventually_lem_18.2.2.2
    by_cases h : 1 ≤ w.artinGaloisDef_1328
    · exact le_trans (le_trans (le_self_pow₀ h (by norm_num)) h_lt_hyp_1864) h_le_hyp_13252
    · push_neg at h; linarith
  have h_step_hyp_21172 : 0 ≤ D.z := by
    have hq : (1 : ℝ) ≤ matrix_linear_exists_lem_1364 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne matrix_linear_exists_lem_1364)
    have := Real.log_nonneg hq
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) this) D.val_fld_4556
  have h_cont_hyp_184 : H (fun o i => X i o) ≤ S ^ 2 := by
    rw [hX.H]
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_pow, Real.log_pow,
      Nat.cast_mul]
    have hκ : (Fintype.card κ : ℝ) ≤ T := D.card_le
    calc ((Fintype.card κ : ℝ) * D.N) * ((Fintype.card w.D : ℝ) * Real.log matrix_linear_exists_lem_1364)
        ≤ ((Fintype.card κ : ℝ) * D.N) * D.z := mul_le_mul_of_nonneg_left D.val_fld_4556 (by positivity)
      _ ≤ (T * S) * T := by
          apply mul_le_mul (mul_le_mul hκ h_le_hyp_12420 (by positivity) (by linarith)) D.core_arithmetic_le_lem_4808 h_step_hyp_21172 (by positivity)
      _ = T ^ 2 * S := by ring
      _ ≤ S * S := mul_le_mul_of_nonneg_right hTS hS0.le
      _ = S ^ 2 := by ring
  have h_step_hyp_27468 : Loc (fun o i => X i o) := hX.1
  have h_step_hyp_30144 : IsConvexMeasureEqPred184 (fun o (i : κ × Fin D.N) => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have h_step_hyp_60086 : IsConvexMeasureEqPred184 (fun o (i : κ × Fin D.N) => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o))
      (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [hi]
  have mvpolyPolyProdDef_12 : IsConvexMeasureEqPred184 (fun o i => D.artinGaloisDef_860 X i o) (fun o i => X i o) := by
    intro o o' h; funext i
    have hi : X i o = X i o' := congrFun h i
    simp only [ArtinGaloisNs2172.artinGaloisDef_860, ArtinGaloisNs2172.artinGaloisDef_122, ArtinGaloisNs2172.artinGaloisDef_352, CombinatoricsGraphNs232.artinGaloisDef_1058, hi]
  set e : ℝ := (S ^ 20)⁻¹ with h_step_hyp_55846
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hrange : 10 * S ^ 2 / e ≤ S ^ (c₁ + 110) := by
    rw [h_step_hyp_55846, div_inv_eq_mul]
    calc 10 * S ^ 2 * S ^ 20 ≤ S * S ^ 2 * S ^ 20 := by gcongr; linarith
      _ = S ^ 23 := by ring
      _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
  have h_le_hyp_3772 : w.artinGaloisDef_1328 * (S + 1) ≤ S ^ 3 := by
    calc w.artinGaloisDef_1328 * (S + 1) ≤ S * (S + 1) := mul_le_mul_of_nonneg_right prop_fld_2202 (by linarith)
      _ ≤ S ^ 3 := by nlinarith
  have h_le_hyp_2462 : 1 ≤ (D.N : ℝ) * S := one_le_mul_of_one_le_of_one_le hN1 hS1
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, m ≤ c₁ + 2 → S ^ m ≤ (D.N * S) ^ (c₁ + 2) := fun m hm =>
    le_trans (pow_le_pow_right₀ hS1 hm) (pow_le_pow_left₀ hS0.le (le_mul_of_one_le_left hS0.le hN1) _)
  set ρ : ℕ := ⌈S ^ 10⌉₊ with h_step_hyp_18288
  have h_le_hyp_10326 : (1 : ℝ) ≤ ρ := by
    have : 0 < ρ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have h_le_hyp_5268 : (ρ : ℝ) ≤ 2 * S ^ 10 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ S ^ 10)).le
    have h2 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ hS1
    linarith
  have h_lt_hyp_894 : (0 : ℝ) < ρ := by linarith
  have hr : (((ρ : ℝ).toNNReal : ℝ≥0) : ℝ) = ρ := Real.coe_toNNReal _ (Nat.cast_nonneg _)
  refine ⟨S ^ 3, ρ * S ^ 3, by positivity, deriv_coeff_nat_deg_le_lem_6 3 (by omega), by positivity, ?_, ?_, ?_, ?_⟩
  · calc (ρ : ℝ) * S ^ 3 ≤ 2 * S ^ 10 * S ^ 3 := by gcongr
      _ ≤ S * S ^ 10 * S ^ 3 := by gcongr; linarith
      _ = S ^ 14 := by ring
      _ ≤ _ := deriv_coeff_nat_deg_le_lem_6 14 (by omega)
  · have hA := artin_galois_prop_lem_1498 w (Loc.convex_measure_eq_lem_7476 h_step_hyp_27468 h_step_hyp_30144) hS1 he0 he1 ((log_card_sum_le_lem_82 h_step_hyp_27468 h_step_hyp_30144).trans h_cont_hyp_184)
    exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hA hrange h_le_hyp_3772 le_rfl
  · have hA := artin_galois_prop_lem_1498 w (Loc.convex_measure_eq_lem_7476 h_step_hyp_27468 h_step_hyp_60086) hS1 he0 he1 ((log_card_sum_le_lem_82 h_step_hyp_27468 h_step_hyp_60086).trans h_cont_hyp_184)
    exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hA hrange h_le_hyp_3772 le_rfl
  · have h_lt_hyp_520 : 0 < e / ρ := div_pos he0 h_lt_hyp_894
    have h_le_hyp_10912 : e / ρ ≤ 1 := (div_le_one h_lt_hyp_894).mpr (he1.trans h_le_hyp_10326)
    have hA := CombinatoricsGraphNs232.ConvexMeasureNs14.smul w
      (artin_galois_prop_lem_1498 w (Loc.convex_measure_eq_lem_7476 h_step_hyp_27468 mvpolyPolyProdDef_12) hS1 h_lt_hyp_520 h_le_hyp_10912 ((log_card_sum_le_lem_82 h_step_hyp_27468 mvpolyPolyProdDef_12).trans h_cont_hyp_184)) ((ρ : ℝ).toNNReal)
    rw [hr] at hA
    refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hA ?_ ?_ ?_
    · have e1 : (ρ : ℝ) * (10 * S ^ 2 / (e / ρ)) = 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 := by
        rw [h_step_hyp_55846]; field_simp
      rw [e1]
      calc 10 * (ρ : ℝ) ^ 2 * S ^ 2 * S ^ 20 ≤ 10 * (2 * S ^ 10) ^ 2 * S ^ 2 * S ^ 20 := by gcongr
        _ = 40 * S ^ 42 := by ring
        _ ≤ S * S ^ 42 := by gcongr; linarith
        _ = S ^ 43 := by ring
        _ ≤ S ^ (c₁ + 110) := pow_le_pow_right₀ hS1 (by omega)
    · exact mul_le_mul_of_nonneg_left h_le_hyp_3772 h_lt_hyp_894.le
    · exact le_of_eq (by field_simp)

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1464
