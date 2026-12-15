module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureDefsNsDefsConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2134MatrixAbsEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1772ConvexMeasureInj
public import Proofs.ConvexMeasure.ConvexMeasureNs1948ZmodZmod182
public import Proofs.ConvexMeasure.ConvexMeasureNs1408LogSumLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs234.ConvexMeasureNs1492

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureDefsNs

theorem convex_measure_prop_lem_424 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ h_step_hyp_54004 : ConvexMeasureNs1988 w Γ} {y absDef_186 : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act h_step_hyp_54004 absDef_186 δ) (h₁ : MatrixLinearExpansionNs ξ h_step_hyp_54004 0) (h₂ : MatrixLinearExpansionNs y absDef_186 0) :
    Le act ξ y δ := by
  have h₁' : MatrixLinearExpansionNs h_step_hyp_54004 ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : MatrixLinearExpansionNs absDef_186 y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := convex_measure_prop_lem_1752 (convex_measure_prop_lem_472 h h₁') h₂'
  simpa using this

theorem convex_measure_prop_of_log_inj_lem_14 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ) (C : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ∀ v : Node2,
      Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (m : ℝ≥0)) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  refine ⟨3000, fun c hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 C hS 𝓔 _ IsMatrixLinearNePred4 _ _ N₁ _ hN₁ v => ?_⟩
  have hT := hE.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.core_arithmetic_le_lem_686
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_card_le_hyp_188 : (κ : ℝ) * (m + 1) ≤ Θ ^ 3 := by
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
    have hm1 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith [hS.core_arithmetic_le_lem_686]
    calc (κ : ℝ) * (m + 1) ≤ Θ * Θ ^ 2 := mul_le_mul hS.val_fld_5624 hm1 (by positivity) h_le_hyp_6660
      _ = Θ ^ 3 := by ring
  have prop_fld_1586 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 hc) hS.prop_fld_538
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast Θ 3000, ← Real.rpow_mul h_le_hyp_6660, ← Real.rpow_natCast Θ 3]
      norm_num
    rw [h3] at h2
    exact h2
  have hκ := h_card_le_hyp_188.trans prop_fld_1586
  have h_le_hyp_4102 : (N₁ : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (Nat.cast_nonneg _)) hN₁
  have h_step_hyp_29566 : N₁ ≤ N := by
    have : (N₁ : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)) h_le_hyp_4102
    exact_mod_cast this
  have hsum := ConvexMeasureNs1408.log_sum_le_lem_144 hT val_fld_4070 (Nat.cast_nonneg N₁) h_le_hyp_4102 hκ
  have hact : ∀ D : MatrixLinearNs1586 κ m → ZMod N₁, Function.Bijective fun x : MatrixLinearNs2330 𝓔 N => zmodDef_64 x D :=
    fun D => ConvexMeasureNs1948.convex_measure_eq_of_bij_zmod_lem 𝓔 D
  have h_step_hyp_15398 : 0 ≤ (κ : ℝ) * (m + 1) * N₁ / N := by positivity
  have hτ := ConvexMeasureNs1948.card_zmod_ne_zero_lem (𝓔 := 𝓔) (N := N) (N₁ := N₁)
  have hh : Real.log (Fintype.piFinset fun _ : MatrixLinearNs1586 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have h_abs_hyp_36 : ∀ i : ℕ, Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁))
      (IsAbsIffPred10 (w := w) 1 fun a => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N a))
      (IsAbsIffPred10 1 (id : (MatrixLinearNs1586 κ m → ZMod N₁) → MatrixLinearNs1586 κ m → ZMod N₁))
      (2 * artinGaloisDef_72 ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro i
    refine ⟨hact, fun A X h_log_hyp_334 => ?_⟩
    simp only [convex_measure_prop_lem_1630, one_smul]
    refine ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1772.convex_measure_prop_of_inj_bij_lem_2 hact (fun a => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N a)) id
      (ConvexMeasureNs1948.zmodZmodDef_182 𝓔 N)
      (fun e u x => x + IsConvexMeasureLePred98 v i (fun α => ((e α).val : ℤ)) - IsConvexMeasureLePred98 v i ((N : ℤ) • u))
      (fun e u x y hxy => by simpa using hxy) (fun a d => ?_) 0 _
      (fun a d => ConvexMeasureNs1948.convex_measure_mem_of_zmod_lem_8 h_step_hyp_29566 a d) h_step_hyp_15398 hτ hh A X h_log_hyp_334
    simp only [ConvexMeasureNs1948.convex_measure_eq_of_zmod_lem_452, ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs2134.convex_measure_eq_lem_3076, ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs2134.convex_measure_eq_lem_478, id]
  have hright : MatrixLinearExpansionNs (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (m : ℝ≥0) : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod N₁))
      (log_card_sum_le_lem (fun _ => IsAbsIffPred10 (w := w) 1 (id : (MatrixLinearNs1586 κ m → ZMod N₁) → MatrixLinearNs1586 κ m → ZMod N₁)) m) 0 := by
    intro X hX
    have h := convex_measure_prop_lem_1038 (w := w) (Nat.zero_le m) (0 : ℤ)
      (fun (_ : MatrixLinearNs1586 κ m → ZMod N₁) (_ : Unit × Fin (0 + 1)) => (0 : ℤ)) X hX
    simp only [Nat.not_lt_zero, ↓reduceIte] at h
    convert h using 2
    simp [ConvexMeasureNs1988.coreArithmeticDef_2316, convex_measure_prop_lem_130, convexMeasureDef_10, convexMeasureDef_194]
  refine polynomial_rings_prop_lem_1776 (convex_measure_prop_lem_424 (convex_measure_prop_of_bij_card_lem_2 hact m
    (t := fun i => IsAbsIffPred10 (w := w) 1 fun a => IsConvexMeasureLePred98 v i (convexMeasureDef_790 𝓔 N a))
    (y := fun _ => IsAbsIffPred10 (w := w) 1 (id : (MatrixLinearNs1586 κ m → ZMod N₁) → MatrixLinearNs1586 κ m → ZMod N₁))
    (δ := fun _ => 2 * artinGaloisDef_72 ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3))
    (fun i _ => h_abs_hyp_36 i)) (convex_measure_prop_lem_1174 m v _) hright) hsum

end ArtinDedekindLSeries.Filter.ConvexMeasureNs234.ConvexMeasureNs1492

end
