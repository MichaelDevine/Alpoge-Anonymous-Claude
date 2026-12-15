import Proofs.CoreArithmetic.CoreArithmeticNs2126MonoAbsLe
import Proofs.WittSubspace.CoreArithmeticNs2126SumEq2612
import Proofs.PolynomialRings.CoreArithmeticNs2126AbelianHeightsLe

noncomputable section
namespace Arithmetic2.PointBounds
open NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.EffectiveForm (Exceptional)
open AbcStatement (tower)

private theorem log_abs_le_lem_124 (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans (Nat.lt_two_pow_self).le

private theorem fin_place_log_height_exists_of_log_lem (E : ℕ → ℕ) (hQ : MatrixLinearQuotientsNs E) {g n B : ℕ} (hn : n ≤ g) (h_le_hyp_13138 : g + 2 ≤ B)
    (h_eq_hyp_3718 : E ((g + 2) ^ 2) ≤ B) (F : Type) [Field F] [NumberField F] (hT₀ : 0 ≤ artinGaloisDef_10 (E ((g + 2) ^ 2)) F)
    (hB : 2 * Real.log (n + 1) + 2 * artinGaloisDef_10 (E ((g + 2) ^ 2)) F ≤ artinGaloisDef_10 B F) (x : Fin n → F) :
    Exceptional B x ∨ logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), WittSubspaceNs1084.logNorm w) +
      finrank ℚ F * artinGaloisDef_10 B F := by
  by_cases hz : ∃ k, CoreArithmeticNs2126.sum_eq_lem_2612 x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, CoreArithmeticNs2126.mvpoly_poly_sum_ne_zero_lem id, CoreArithmeticNs2126.mvpoly_poly_sum_prop_lem (by omega) id, ?_⟩
      simpa [CoreArithmeticNs2126.sum_eq_lem_2612] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, CoreArithmeticNs2126.mvpoly_poly_inj_le_lem_8 (by omega) i, by simpa [CoreArithmeticNs2126.sum_eq_lem_2612] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨CoreArithmeticNs2126.mvpoly_poly_sum_prop_lem (by nlinarith) _, CoreArithmeticNs2126.mvpoly_poly_eq_lem_34 _⟩
      | some i => exact ⟨CoreArithmeticNs2126.mvpoly_poly_inj_le_lem_8 (by nlinarith) _, CoreArithmeticNs2126.mvpoly_poly_eq_lem_34 _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (CoreArithmeticNs2126.sum_eq_lem_2612 x) CoreArithmeticNs2126.matrixDetDef_66
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [CoreArithmeticNs2126.sum_eq_lem_2612])
    (fun s k => by
      cases k with
      | none => simp [CoreArithmeticNs2126.matrixDetDef_66, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [CoreArithmeticNs2126.matrixDetDef_66, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | core_arithmetic_eq_lem_7230
  · left
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hE
    exact ⟨H, h_ne_zero_hyp_280, CoreArithmeticNs2126.witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_60686 (by omega), h_step_hyp_45232⟩
  right
  obtain ⟨a, b, ha, hb, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := CoreArithmeticNs2126.coeff_eq_of_val_lem x hz
  have mvpoly_poly_ideal_exists_lem_42 := core_arithmetic_eq_lem_7230 a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at mvpoly_poly_ideal_exists_lem_42
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), WittSubspaceNs1084.logNorm w
  set d := finrank ℚ F
  set T₀ := artinGaloisDef_10 (E ((g + 2) ^ 2)) F
  set T := artinGaloisDef_10 B F
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => CoreArithmeticNs2126.log_ne_zero_lem_22 w
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => CoreArithmeticNs2126.log_height_le_lem_96 x i
  have hc := CoreArithmeticNs2126.log_height_finrank_log_le_lem_20 x
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with h_step_hyp_17980
  have hα0 : 0 ≤ α := one_div_nonneg.2 (by positivity)
  have h_le_hyp_7408 : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [h_step_hyp_17980, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h_le_hyp_848 : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_le_hyp_7408 hY)
  have h_log_le_hyp_998 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set K : ℝ := d * Real.log (n + 1) + d * T₀ with h_step_hyp_26958
  have hK0 : 0 ≤ K := by positivity
  have h_step_hyp_42054 : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have h_mem_hyp_2592 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have coreArithmeticDef_2274 : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [coreArithmeticDef_2274]
    exact mul_le_mul_of_nonneg_left h_step_hyp_42054 (by positivity)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ d * T := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ = d * (2 * Real.log (n + 1) + 2 * T₀) := by rw [h_step_hyp_26958]; ring
      _ ≤ d * T := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg d)
  nlinarith

theorem witt_subspace_le_lem_896 : WittSubspaceNs90 := by
  intro hS h_step_hyp_61046 hF g n hn F _ _ x
  beta_reduce
  have h_eq_hyp_914 := CoreArithmeticNs2126.core_arithmetic_le_lem_1794 g
  have h_le_hyp_13138 : g + 2 ≤ tower 3 (10 ^ 26 * (g + 1) ^ 30) := by
    refine le_trans ?_ (log_abs_le_lem_124 3 _)
    calc g + 2 ≤ 1 * (g + 1) ^ 30 + 1 * (g + 1) ^ 30 := by
          have := Nat.le_self_pow (by norm_num : 30 ≠ 0) (g + 1); omega
      _ ≤ 10 ^ 26 * (g + 1) ^ 30 := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
  have hT₀ : 0 ≤ artinGaloisDef_10 (tower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1) F := by
    obtain ⟨-, h⟩ := hS F
    obtain ⟨h1, h2, -⟩ := h (tower 3 (10 ^ 15 * (((g + 2) ^ 2 + 1) ^ 3 + 1) ^ 5) + 1)
    rw [h2]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact fin_place_log_height_exists_of_log_lem (fun g => tower 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1) (h_step_hyp_61046 hS _ hF) hn h_le_hyp_13138
    (by omega) F hT₀ (CoreArithmeticNs2126.log_le_lem_60 hS hn F) x

end Arithmetic2.PointBounds
