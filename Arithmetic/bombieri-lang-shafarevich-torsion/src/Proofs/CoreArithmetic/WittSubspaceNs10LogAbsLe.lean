import Proofs.PolynomialRings.WittSubspaceNs10LogStruct48

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open NumberField

private theorem log_abs_le_lem_66 (a b : ℤ) : Arithmetic2.artinGaloisDef (a * b) ≤ Arithmetic2.artinGaloisDef a + Arithmetic2.artinGaloisDef b := by
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem core_arithmetic_le_lem_3810 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    logNorm (x * y) ≤ logNorm x + logNorm y := by
  unfold logNorm
  rw [map_mul, ← add_div]
  gcongr
  exact log_abs_le_lem_66 _ _

private theorem sum_prod_le_lem_28 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α] (t : Finset α)
    (f : α → 𝓞 F) : logNorm (∏ i ∈ t, f i) ≤ ∑ i ∈ t, logNorm (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [logNorm, Arithmetic2.artinGaloisDef]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (core_arithmetic_le_lem_3810 _ _).trans (add_le_add le_rfl ih)

private theorem core_arithmetic_eq_lem_22368 (k : ℕ) : (wittSubspaceDef_442 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [wittSubspaceDef_442]

theorem core_arithmetic_le_lem_6450 : LogNormStruct6 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk matrix_eq_zero_lem_168 hL h_mem_hyp_1966 hM h_matrix_hyp_10 hm
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_hyp_660 : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, h_step_hyp_10646⟩ := h_mem_hyp_1966 j hj
    obtain ⟨-, h_step_hyp_48842, diff_on_diff_exists_lem_8, -⟩ := hm ⟨j, hj⟩
    have matrix_linear_exists_lem_288 : mvpolyPolyDef_1106 z U V (IsWittSubspaceLtPred54 u s j) = U ⟨j, hj⟩ := by simp [IsWittSubspaceLtPred54, hj, mvpolyPolyDef_1106]
    rw [matrix_linear_exists_lem_288]
    refine ⟨?_, h_step_hyp_48842, div_nonneg hγ zero_le_two, ?_⟩
    · unfold wittSubspaceDef_442
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (logNorm (U ⟨j, hj⟩) / J) := by
        refine h_step_hyp_10646.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (logNorm (U ⟨j, hj⟩) / (2 * J)) = g j * (logNorm (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [core_arithmetic_eq_lem_22368, h3]
      linarith
  · have hsum : ∑ j, logNorm (m j) ≤ J := by
      calc ∑ j, logNorm (m j) ≤ ∑ _j : Fin s, Real.log (9 * finrankExpDef_2 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * finrankExpDef_2 F ^ 2) := by simp
        _ ≤ J := by
          by_cases h_le_hyp_4022 : 0 ≤ Real.log (9 * finrankExpDef_2 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) h_le_hyp_4022).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc logNorm (M * ∏ j, m j) ≤ logNorm M + ∑ j, logNorm (m j) :=
          (core_arithmetic_le_lem_3810 _ _).trans (add_le_add le_rfl (sum_prod_le_lem_28 _ _))
      _ ≤ k * J + J := add_le_add h_matrix_hyp_10 hsum
      _ ≤ (wittSubspaceDef_442 k : ℝ) * (2 * J) := by
        rw [core_arithmetic_eq_lem_22368]
        nlinarith [mul_nonneg (sub_nonneg.2 schemes_curves_mem_lem_272) matrix_eq_zero_lem_168.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 schemes_curves_mem_lem_272) (sub_nonneg.2 schemes_curves_mem_lem_272)) matrix_eq_zero_lem_168.le]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
