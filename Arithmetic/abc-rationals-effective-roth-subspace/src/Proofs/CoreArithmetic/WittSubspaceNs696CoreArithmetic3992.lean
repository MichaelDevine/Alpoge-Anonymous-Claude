import Proofs.WittSubspace.Subspace2WittSubspaceStruct306Part2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField

theorem core_arithmetic_prop_lem_3992 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred166 A)
    (hP : InfPlaceFinPlaceStruct6 C) (h_le_hyp_10528 : WittSubspaceStruct306) (hNe : WittSubspaceStruct118) (h_step_hyp_23480 : FinPlaceDiscrLogStruct) :
    IsWittSubspaceLePred6 (wittSubspaceDef_622 A C) := by
  intro n q d t hn K _ _ hd L hgen x hx h_step_hyp_47216 h_eq_hyp_6070
  obtain ⟨h_le_hyp_4022, hD0, _, hLr⟩ := h_step_hyp_23480 K n q L ∅
  have h_le_hyp_4878 : 1 ≤ infPlaceFinPlaceDiscrDef L := by simp only [infPlaceFinPlaceDiscrDef]; linarith
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have val_fld_5594 : (0 : ℝ) ≤ C n q := Nat.cast_nonneg _
  have matrix_linear_eq_lem_13314 : ((2 * (t + 1) * C n q + 1 : ℕ) : ℝ) ≤ wittSubspaceDef_622 A C n q d t := by
    exact_mod_cast le_max_right _ _
  have haS : ((A n q d (2 * t + 1) : ℕ) : ℝ) ≤ wittSubspaceDef_622 A C n q d t := by
      exact_mod_cast le_max_left _ _
  push_cast at matrix_linear_eq_lem_13314
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ wittSubspaceDef_622 A C n q d t := by nlinarith
  have hpos : 0 ≤ (wittSubspaceDef_622 A C n q d t : ℝ) * infPlaceFinPlaceDiscrDef L := by positivity
  have hx0 : 0 ≤ affineHeight x := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have matrix_linear_mem_lem_1702 := h_le_hyp_10528 K n q L x
  by_cases hq : q ≤ n
  · have matrix_linear_lt_lem_254 : (q : ℝ) ≤ n := by exact_mod_cast hq
    have : ((q : ℝ) - n - 1 / ((t     : ℝ) + 1)) * affineHeight x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg  (by linarith) hx0
    linarith
  push_neg at hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have h_le_hyp_5712 : listHeight L ≤ (wittSubspaceDef_622 A C n q d t : ℝ) * infPlaceFinPlaceDiscrDef L := by
    have : listHeight L ≤ infPlaceFinPlaceDiscrDef L := by simp only [infPlaceFinPlaceDiscrDef]; linarith
    nlinarith
  have h_le_hyp_5122 : ∀ j, L j ⬝ᵥ x ≠ 0 := fun j =>
    h_step_hyp_47216 (L j) (hNe K n q L hn1 hq.le hgen j) ((hLr j).trans h_le_hyp_5712)
  obtain ⟨T, h_eq_hyp_2504, IsArtinGaloisExistsPred252, hfr, hineq⟩ := hP K n q L hn1 hq hgen x hx h_le_hyp_5122
  have h_step_hyp_20170 : (A n q d (2 * t + 1) : ℝ) * infPlaceFinPlaceDiscrDef L ≤ (wittSubspaceDef_622 A C n q d t : ℝ) * infPlaceFinPlaceDiscrDef L :=
    mul_le_mul_of_nonneg_right haS (by linarith)
  have h_step_hyp_30618 : ∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ (A n q d (2 * t + 1) : ℝ) * infPlaceFinPlaceDiscrDef L → y ⬝ᵥ x ≠ 0 :=
    fun y hy h => h_step_hyp_47216 y hy (h.trans h_step_hyp_20170)
  have h_step_hyp_33912 : (A n q d (2 * t + 1) : ℝ) * infPlaceFinPlaceDiscrDef L < affineHeight x := lt_of_le_of_lt h_step_hyp_20170 h_eq_hyp_6070
  have key := hS n q d (2 * t + 1) hn K hd L x hx h_step_hyp_30618 h_step_hyp_33912 T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hfr
  have hcast : (((2 * t + 1 : ℕ) : ℝ) + 1) = 2 * ((t : ℝ) + 1) := by push_cast; ring
  rw [hcast] at key
  have h_card_hyp_78 : (C n q : ℝ) * infPlaceFinPlaceDiscrDef L * (2 * ((t : ℝ) + 1)) ≤ affineHeight x := by
    have : (2 * ((t : ℝ) + 1) * C n q + 1) * infPlaceFinPlaceDiscrDef L ≤ (wittSubspaceDef_622 A C n q d t : ℝ) * infPlaceFinPlaceDiscrDef L :=
      mul_le_mul_of_nonneg_right matrix_linear_eq_lem_13314 (by linarith)
    nlinarith
  have h_le_hyp_13494 : (C n q : ℝ) * infPlaceFinPlaceDiscrDef L ≤ (1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1))) * affineHeight x := by
    have hdiff : 1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact h_card_hyp_78
  nlinarith

end ExplicitBounds.WittSubspaceNs696
