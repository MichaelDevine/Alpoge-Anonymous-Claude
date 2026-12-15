import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_150 polynomialRingsDef_1130 polynomialRingsDef_592)

namespace CombinatoricsGraphNs898

variable {F : Type} [Field F] [NumberField F]

theorem polynomial_rings_eq_zero_lem_354 (hH : InfPlaceFinrankLogStruct4) : logNorm (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by simp [Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2, NumberField.house]
  linarith

theorem sum_prod_le_lem_26 (hH : InfPlaceFinrankLogStruct4) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    logNorm (M * ∏ i ∈ Finset.range t, f i) ≤ logNorm M + ∑ i ∈ Finset.range t, logNorm (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end CombinatoricsGraphNs898

open CombinatoricsGraphNs898 in
theorem combinatorics_graph_lt_lem_200 : IsWittSubspaceNeZeroPred46 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M matrix_eq_zero_lem_168 hz hg hM h_matrix_hyp_10
  have core_arithmetic_exists_lem_758 : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast core_arithmetic_exists_lem_758
  have h_lt_hyp_660 : (0 : ℝ) < k := by linarith
  have h_ne_hyp_406 : (k : ℝ) ≠ 0 := ne_of_gt h_lt_hyp_660
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr h_lt_hyp_660
  have hL : ∀ j, 0 ≤ logNorm (z (u j)) ∧ logNorm (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have coeff_ne_zero_of_val_lem : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, polynomial_rings_eq_zero_lem_354 hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : absProdDef_2 s z u M ≠ 0 := by
    unfold absProdDef_2
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact coeff_ne_zero_of_val_lem j j.isLt
  have mvpoly_poly_supp_mem_lem_114 : ((polynomialRingsDef_1130 k : ℕ) : ℝ) = 4 * k := by simp [polynomialRingsDef_1130]
  have h_le_hyp_1824 : ((polynomialRingsDef_150 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [polynomialRingsDef_150]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨h_ne_zero_hyp_298, h_le_hyp_8336, hγ'⟩ := hg j hj
    have h_lt_hyp_1896 : (0 : ℝ) < 4 * k := by linarith
    have e1 : polynomialRingsDef_592 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [polynomialRingsDef_592, mvpoly_poly_supp_mem_lem_114]
    refine ⟨?_, coeff_ne_zero_of_val_lem j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans h_ne_zero_hyp_298 (le_trans (Nat.le_self_pow (by norm_num) k) (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold absProdDef_2
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i)) (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [mvpoly_poly_supp_mem_lem_114]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) h_lt_hyp_1896.le
    · have e2 : (g j : ℝ) * (logNorm (z (u j)) / ((polynomialRingsDef_1130 k : ℕ) * J)) = (g j * (logNorm (z (u j)) / J)) / (4 * k) := by
        rw [mvpoly_poly_supp_mem_lem_114]; field_simp
      rw [e1, e2, h_le_hyp_1824]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) = (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have core_arithmetic_eq_lem_1694 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have h_step_hyp_47216 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have log_height_le_lem_26 : (γ j + 1 / k) / (4 * k) ≤ (g j * (logNorm (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have h_coeff_eq_hyp_4 : logNorm (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ matrix_eq_zero_lem_168]; linarith [(hL j).2]
      have h_le_hyp_10704 : 0 ≤ logNorm (z (u j)) / J := div_nonneg (hL j).1 matrix_eq_zero_lem_168.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast h_ne_zero_hyp_298
      have := mul_le_mul hgk h_coeff_eq_hyp_4 h_le_hyp_10704 (by linarith)
      nlinarith
  · have h_step_hyp_30772 : logNorm (absProdDef_2 s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold absProdDef_2
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (sum_prod_le_lem_26 hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, logNorm (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [h_le_hyp_1824, mvpoly_poly_supp_mem_lem_114]
    have h_le_hyp_2760 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right h_le_hyp_2760 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
