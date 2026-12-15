import Proofs.WittSubspace.Subspace2InfPlaceFinPart8
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField

theorem core_arithmetic_prop_lem_3848 {A : ℕ → ℕ → ℕ → ℕ} (hS : IsWittSubspaceLePred142 A) (hSP : InfPlaceFinPlaceFinrankStruct2)
    (hT : LogSumStruct2) (h0 : WittSubspaceStruct206) (h_step_hyp_23480 : FinPlaceDiscrLogStruct) : IsWittSubspaceLePred118 (kappa40 A) := by
  intro n d t hn K _ _ hd x hsum h_eq_hyp_8556
  obtain ⟨T, h_eq_hyp_2504, IsArtinGaloisExistsPred252, hfr, hN1, h_eventually_hyp_130⟩ := hSP K n hn x hsum h_eq_hyp_8556
  obtain ⟨h_le_hyp_4298, h_step_hyp_26390⟩ := hT K n (by omega) x hsum h_eq_hyp_8556
  obtain ⟨_, hD0, h_step_hyp_9306, _⟩ := h_step_hyp_23480 K n 0 (fun _ => 0) T
  have h_lt_hyp_842 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h_le_hyp_9568 : 0 ≤ IsFinPlaceIdealNormIdealExistsPred4 x := by rw [← hN1]; positivity
  have h_ne_zero_hyp_280 : infPlaceFinPlaceDiscrDef (wittSubspaceDef_928 (K := K) n) = 1 + Real.log |(discr K : ℝ)| := h0 K n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h_log_le_hyp_1000 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h_card_le_hyp_258 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcast : (kappa40 A n d t : ℝ) = (A n d ((t + 1) * (n.choose 2 + 1)) : ℝ) + 2 * n * n := by
    simp only [kappa40]; push_cast; ring
  rw [hcast, ← hN1]
  set t' : ℕ := (t + 1) * (n.choose 2 + 1) with ht'
  have ha0 : (0 : ℝ) ≤ (A n d t' : ℝ) := Nat.cast_nonneg _
  have h_discr_log_le_hyp : (1 : ℝ) ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have val_fld_4070 : 0 ≤ Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ) := by positivity
  have hnn : (n : ℝ) * n ≤ (n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|) :=
    le_mul_of_one_le_right (by positivity) h_discr_log_le_hyp
  have h_step_hyp_63368 : (n : ℝ) * Real.log n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left h_card_le_hyp_258 (by positivity)
  have hright : 0 ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank
      ℚ K : ℝ)) :=
    by positivity
  have h_mem_hyp_4096 : 0 ≤ (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have h_log_le_hyp_470 : (0 : ℝ) ≤ n * Real.log n := by positivity
  by_cases h_eq_hyp_6070 : (A n d t' : ℝ) * infPlaceFinPlaceDiscrDef (wittSubspaceDef_928 (K := K) n) < affineHeight (fun j : Fin n => x j.succ)
  · have key := hS n d t' hn K hd x hsum h_eq_hyp_8556 h_eq_hyp_6070 T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hfr
    have he'0 : (0 : ℝ) ≤ 1 / ((t' : ℝ) + 1) := by positivity
    have hmono : ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight (fun j : Fin n => x j.succ) ≤
        ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight x := mul_le_mul_of_nonneg_left h_le_hyp_4298 (by positivity)
    have core_arithmetic_exists_lem_630 : ((n : ℝ) + 1) * affineHeight x - n * Real.log n ≤ ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * affineHeight x +
        (n.choose 2 : ℝ) * (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ)) := by linarith
    have h_le_hyp_13002 : (1 : ℝ) ≤ t' := by
      have : 1 ≤ t' := by rw [ht']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hinv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) = 1 := by field_simp
    have h_eq_hyp_2684 : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) * affineHeight x = affineHeight x := by rw [hinv, one_mul]
    have hmul := mul_le_mul_of_nonneg_left core_arithmetic_exists_lem_630 (by positivity : (0 : ℝ) ≤ (t' : ℝ) + 1)
    have h_eq_hyp_1326 : (t' : ℝ) * affineHeight x ≤ ((t' : ℝ) + 1) * ((n.choose 2 : ℝ) *
        (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ))) + ((t' : ℝ) + 1) * (n * Real.log n) := by
      linarith
    have hte : (t' : ℝ) * (1 / ((t : ℝ) + 1)) = (n.choose 2 : ℝ) + 1 := by
      rw [ht']; push_cast; field_simp
    have hb1 : ((t' : ℝ) + 1) * (n.choose 2 : ℝ) ≤ (t' : ℝ) * ((n.choose 2 : ℝ) + 1 / ((t : ℝ) +
        1)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb1 val_fld_4070
    have h3 := mul_le_mul_of_nonneg_right h_le_hyp_13002 h_log_le_hyp_470
    have hfin : (t' : ℝ) * affineHeight x ≤ (t' : ℝ) * (((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n)) := by
      linarith
    have hh' : affineHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (finPlaceIdealNormIdealDef_4 T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n) :=
      le_of_mul_le_mul_left hfin (by linarith)
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith
  · push_neg at h_eq_hyp_6070
    rw [h_ne_zero_hyp_280] at h_eq_hyp_6070
    have hn2 : (n : ℝ) ≤ n * n := le_mul_of_one_le_right (by positivity) hn1
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith

end ExplicitBounds.WittSubspaceNs696
