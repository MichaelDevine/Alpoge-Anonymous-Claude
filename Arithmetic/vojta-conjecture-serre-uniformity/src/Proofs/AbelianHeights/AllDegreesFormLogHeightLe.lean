import Proofs.PolynomialRings.AllDegreesFormIntegralPolynomialRings362

namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial PlacedTensorLiouville Arithmetic2.D WittSubspaceNs70

private theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem abelian_heights_eq_lem_1028 : IsPolynomialRingsEqPred934 := by
  intro B hT hD h_step_hyp_59878 δ K _ _ i G H IsPolyCoeffNatDegLePred6 h_step_hyp_34514 hH P hP j
  obtain ⟨h0, hmono, IsSumExistsPred28, habs, hmul⟩ := hT K
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (δ + 2) ^ 216 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (δ + 2) ^ 6 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = q * (S + 1) := ⟨_, rfl⟩
  have h_step_hyp_52800 : sumDef_630 B δ = 4 * C := by
    simp only [sumDef_630]
    rw [← hS, ← hq, hC, mul_assoc]
  have hpq : p ≤ q := by rw [hp, hq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have polynomial_rings_eq_lem_774 : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow _ _ (by omega)
  have val_fld_5610 : 1 ≤ C := by rw [hC]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpS : p * S ≤ C := by rw [hC]; exact Nat.mul_le_mul hpq (Nat.le_succ S)
  have hx : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
  have linear_recurrence_eq_lem_486 : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have linear_recurrence_eq_lem_500 : ((δ : ℝ) + 2) ^ 210 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have linear_recurrence_eq_lem_320 : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 6 := one_le_pow₀ hx
  have linear_recurrence_eq_lem_844 : ((δ : ℝ) + 2) ^ 6 * ((δ : ℝ) + 2) ^ 210 = ((δ : ℝ) + 2) ^ 216 := by rw [← pow_add]
  have linear_recurrence_eq_lem_372 : (q : ℝ) = ((δ : ℝ) + 2) ^ 216 := by rw [hq, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have core_arithmetic_le_of_matrix_zmod_lem : (p : ℝ) = ((δ : ℝ) + 2) ^ 6 := by rw [hp, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  obtain ⟨N, hN, G', α, β, lam, h_step_hyp_17138, h_step_hyp_60666, h_mem_hyp_2430⟩ := hD δ K i G H IsPolyCoeffNatDegLePred6 h_step_hyp_34514 hH
  have matrix_linear_exists_lem_288 := h_mem_hyp_2430 P hP j
  rw [h_step_hyp_52800]
  generalize ((δ : ℝ) + 2) ^ 6 = a at *
  generalize ((δ : ℝ) + 2) ^ 210 = c at *
  generalize ((δ : ℝ) + 2) ^ 216 = e at *
  clear hp hq
  have h_ne_zero_hyp_280 : 0 ≤ H := (log_height_le_lem_88 _).trans (hH 0)
  have hL : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_natCast_nonneg _
  have hE : 0 ≤ finrankLogDef_14 K := add_nonneg (by linarith) (by linarith)
  have hCE : (C : ℝ) * finrankLogDef_14 K ≤ artinGaloisDef_10 C K := by simpa [finrankLogDef_14] using habs C 1 val_fld_5610
  have h_le_hyp_604 : (C : ℝ) ≤ artinGaloisDef_10 C K := IsSumExistsPred28 C
  have h4 : (4 : ℝ) * artinGaloisDef_10 C K ≤ artinGaloisDef_10 (4 * C) K := by exact_mod_cast hmul C 4
  have h_eq_hyp_8728 : ((4 * C : ℕ) : ℝ) = 4 * (C : ℝ) := by push_cast; ring
  rw [h_eq_hyp_8728]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have zmodDef_324 : (C : ℝ) = e * (S + 1) := by rw [hC, ← linear_recurrence_eq_lem_372]; push_cast; ring
  have he1 : (1 : ℝ) ≤ e := by rw [← linear_recurrence_eq_lem_372]; exact_mod_cast polynomial_rings_eq_lem_774
  have heC : e ≤ C := by rw [zmodDef_324]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_le_hyp_9776 : (C : ℝ) * H ≤ 4 * C * H := by
    have : 0 ≤ (C : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_280
    linarith
  rcases matrix_linear_exists_lem_288 with h_step_hyp_47216 | ⟨s, t, hst, h_step_hyp_29500⟩
  · have a1 : c * H ≤ C * H := mul_le_mul_of_nonneg_right (linear_recurrence_eq_lem_500.trans heC) h_ne_zero_hyp_280
    have a2 : c * finrankLogDef_14 K ≤ C * finrankLogDef_14 K := mul_le_mul_of_nonneg_right (linear_recurrence_eq_lem_500.trans heC) hE
    have a3 : c * (H + finrankLogDef_14 K) = c * H + c * finrankLogDef_14 K := by ring
    linarith
  have h_ne_hyp_304 := h_step_hyp_59878 (28 * δ ^ 9) N K G' α β lam h_step_hyp_17138 s t hst
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = B (28 * δ ^ 9) N := ⟨_, rfl⟩
  rw [← hb] at h_ne_hyp_304
  have h_le_hyp_6578 : b ≤ S := by
    rw [hb, hS]
    exact Finset.single_le_sum (f := fun N => B (28 * δ ^ 9) N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have h_le_hyp_6886 : (b : ℝ) ≤ S := by exact_mod_cast h_le_hyp_6578
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have he0 : (0 : ℝ) ≤ e := by linarith
  have h_le_hyp_11054 : (b : ℝ) * polynomialRingsDef_362 G' α β lam ≤ b * (c * (H + finrankLogDef_14 K)) := mul_le_mul_of_nonneg_left h_step_hyp_60666 polynomial_rings_eq_lem_496
  have hP1 : a * (H + 1 + AbcStatement.ht t) ≤ a * (H + 1 + (b * (c * (H + finrankLogDef_14 K)) + artinGaloisDef_10 b K)) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have matrix_linear_eq_lem_5150 : a * (H + 1 + (b * (c * (H + finrankLogDef_14 K)) + artinGaloisDef_10 b K)) =
      (a + e * b) * H + a + e * b * finrankLogDef_14 K + a * artinGaloisDef_10 b K := by rw [← linear_recurrence_eq_lem_844]; ring
  have h_step_hyp_48370 : e * b ≤ e * S := mul_le_mul_of_nonneg_left h_le_hyp_6886 he0
  have artin_galois_eq_lem_10008 : e * S + e ≤ C := by rw [zmodDef_324]; linarith
  have coreArithmeticDef_228 : (a + e * b) * H ≤ C * H := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_280
  have t1 : a ≤ artinGaloisDef_10 C K := by linarith
  have matrix_linear_le_lem_2088 : e * b * finrankLogDef_14 K ≤ artinGaloisDef_10 C K :=
    (mul_le_mul_of_nonneg_right (by linarith : e * b ≤ C) hE).trans hCE
  have t2 : a * artinGaloisDef_10 b K ≤ artinGaloisDef_10 C K := by
    have e1 : a * artinGaloisDef_10 b K ≤ a * artinGaloisDef_10 S K := mul_le_mul_of_nonneg_left (hmono b S h_le_hyp_6578) ha0
    have e2 : (p : ℝ) * artinGaloisDef_10 S K ≤ artinGaloisDef_10 (p * S) K := hmul S p
    have matrix_linear_eq_lem_9940 := hmono _ _ hpS
    rw [core_arithmetic_le_of_matrix_zmod_lem] at e2
    linarith
  linarith

end Arithmetic2.AllDegreesForm
