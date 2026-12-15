module
public import Proofs.ArtinGalois.PolynomialRingsNs518FinrankCardStruct8

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height Real Module

namespace ArtinGaloisNs440

theorem log_height_finrank_log_le_lem_24 (F : Type) [Field F] [NumberField F] (m : ℕ) :
    logHeight₁ (m : F) ≤ finrank ℚ F * log m := by
  have h := logHeight₁_sum_le (K := F) (Finset.range m) (fun _ => (1 : F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
    smul_zero, add_zero, totalWeight_eq_finrank] at h
  exact h

theorem log_height_finrank_sum_le_lem_4 (F : Type) [Field F] [NumberField F] (T : Finset F) (c : F → ℕ)
    (J : ℝ) (matrix_eq_zero_lem_168 : 1 ≤ J) (hT : ∀ t ∈ T, logHeight₁ t ≤ J) (hc : ∀ t, c t ≤ finrank ℚ F ^ 2)
    (hcard : T.card ≤ finrank ℚ F) :
    logHeight₁ (∑ t ∈ T, (c t : F) * t) ≤
      ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := zero_le_one.trans matrix_eq_zero_lem_168
  have h_card_le_hyp_260 : (T.card : ℝ) ≤ finrank ℚ F := by exact_mod_cast hcard
  have h_abs_hyp_36 : ∀ t ∈ T, logHeight₁ ((c t : F) * t) ≤ (finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J := by
    intro t ht
    have hct : (c t : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by exact_mod_cast hc t
    calc logHeight₁ ((c t : F) * t) ≤ logHeight₁ (c t : F) + logHeight₁ t := logHeight₁_mul_le _ _
      _ ≤ finrank ℚ F * log (c t) + J := add_le_add (log_height_finrank_log_le_lem_24 F _) (hT t ht)
      _ ≤ finrank ℚ F * (c t : ℝ) + J := by
        gcongr
        exact log_le_self (Nat.cast_nonneg _)
      _ ≤ (finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J := by gcongr
  have hsum := logHeight₁_sum_le (K := F) T (fun t => (c t : F) * t)
  rw [totalWeight_eq_finrank] at hsum
  have diff_on_diff_exists_lem_8 : log (T.card : ℝ) ≤ finrank ℚ F := (log_le_self (Nat.cast_nonneg _)).trans h_card_le_hyp_260
  have h_eq_hyp_1790 : ∑ t ∈ T, logHeight₁ ((c t : F) * t) ≤
      (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J) := by
    calc ∑ t ∈ T, logHeight₁ ((c t : F) * t)
        ≤ ∑ t ∈ T, ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J) := Finset.sum_le_sum h_abs_hyp_36
      _ = T.card * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hmul : (finrank ℚ F : ℝ) * log (T.card : ℝ) ≤ (finrank ℚ F : ℝ) * finrank ℚ F :=
    mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 core_arithmetic_exists_lem_828
  have h_eq_hyp_322 : 0 ≤ ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4) * (J - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.2 matrix_eq_zero_lem_168)
  nlinarith

theorem log_height_finrank_le_lem_50 (F : Type) [Field F] [NumberField F] (θ : F) (n : ℕ) (hn : n ≠ 0)
    (hle : (n : ℝ) ≤ mulHeight₁ θ) :
    logHeight₁ ((n : F) * θ) ≤ ((finrank ℚ F : ℝ) + 1) * logHeight₁ θ := by
  have diff_on_diff_exists_lem_8 : log (n : ℝ) ≤ logHeight₁ θ :=
    log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hle
  calc logHeight₁ ((n : F) * θ) ≤ logHeight₁ (n : F) + logHeight₁ θ := logHeight₁_mul_le _ _
    _ ≤ finrank ℚ F * log n + logHeight₁ θ := by gcongr; exact log_height_finrank_log_le_lem_24 F n
    _ ≤ finrank ℚ F * logHeight₁ θ + logHeight₁ θ := by gcongr
    _ = ((finrank ℚ F : ℝ) + 1) * logHeight₁ θ := by ring

theorem artin_galois_eq_lem_6410 (F : Type) [Field F] [NumberField F] (θ : F) (n : ℕ) (hn : n ≠ 0)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : IntermediateField.adjoin ℚ {(n : F) * θ} = ⊤ := by
  rw [eq_top_iff, ← hθ, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem := IntermediateField.mem_adjoin_simple_self ℚ ((n : F) * θ)
  have hinv : ((n : F))⁻¹ ∈ IntermediateField.adjoin ℚ {(n : F) * θ} :=
    inv_mem (natCast_mem _ n)
  simpa [hn'] using mul_mem hinv hmem

end ArtinGaloisNs440

open ArtinGaloisNs440 in
theorem artin_galois_eq_lem_7882 : ArtinGaloisNs440 := by
  intro hFG h_step_hyp_33864 hDL h_eq_hyp_7458 d
  refine ⟨2 * ((d : ℝ) - 1) * ((d : ℝ) + 1) * ((d : ℝ) ^ 2 + (d : ℝ) ^ 4 + d) + (d : ℝ) ^ 2 * log 2, ?_⟩
  intro F _ _ hd S J matrix_eq_zero_lem_168 hS hgen
  obtain ⟨T, hTS, hTcard, h_step_hyp_39166⟩ := hFG F S hgen
  obtain ⟨c, hc, h_step_hyp_26250⟩ := h_step_hyp_33864 F T h_step_hyp_39166
  obtain ⟨n, hn, hnle, h_step_hyp_38534⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := log_height_finrank_sum_le_lem_4 F T c J matrix_eq_zero_lem_168 (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := log_height_finrank_le_lem_50 F _ n hn hnle
  have h1 := hDL F _ h_step_hyp_38534 (artin_galois_eq_lem_6410 F _ n hn h_step_hyp_26250)
  have h2 := h_eq_hyp_7458 F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have diff_on_diff_exists_lem_8 := (log_le_log hdisc h1).trans h2
  subst hd
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := zero_le_one.trans matrix_eq_zero_lem_168
  have hpos := zero_le_logHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * log 2 * J :=
    le_mul_of_one_le_right (by positivity) matrix_eq_zero_lem_168
  nlinarith

end Arithmetic2.PolynomialRingsNs518
