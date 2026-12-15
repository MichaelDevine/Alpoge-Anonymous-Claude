import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open MvPolynomial NumberField
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open Arithmetic2.E.WittSubspaceNs908 (polynomialRingsDef_220 polynomialRingsDef_600 ackermannBound polynomialRingsDef_1130 absDef_50 mvpolyPolyDef_390 mvpolyPolyLogDef_4 polynomialRingsDef_772 mvpolyPolySuppDef_14)

private lemma witt_subspace_le_of_prime_lem_16 (hH : InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q.Prime)
    {x : 𝓞 F} (hx : x ≠ 0) :
    (q : ℝ) ^ polynomialRingsDef_1234 q x ≤ house (x : F) ∧ house (x : F) < (q : ℝ) ^ (polynomialRingsDef_1234 q x + 1) := by
  have h1 : 1 ≤ house (x : F) := (hH F x x).1 hx
  have h0 : ⌊house (x : F)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊house (x : F)⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  unfold polynomialRingsDef_1234
  refine ⟨?_, ?_⟩
  · calc (q : ℝ) ^ Nat.log q ⌊house (x : F)⌋₊ = ((q ^ Nat.log q ⌊house (x : F)⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊house (x : F)⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self q h0
      _ ≤ house (x : F) := Nat.floor_le (by linarith)
  · calc house (x : F) < (⌊house (x : F)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((q ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hq.one_lt _)
      _ = (q : ℝ) ^ (Nat.log q ⌊house (x : F)⌋₊ + 1) := by push_cast; rfl

private lemma log_eq_lem_146 (hH : InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    logHeightFinrankDef_2 ((q : 𝓞 F) ^ i) = i * Real.log q := by
  obtain ⟨w, hw⟩ := (hH F ((q : 𝓞 F) ^ i) 0).2.2.1
  have hc : (((q : 𝓞 F) ^ i : 𝓞 F) : F) = ((q ^ i : ℕ) : F) := by push_cast; rfl
  have hh : house (((q : 𝓞 F) ^ i : 𝓞 F) : F) = (q : ℝ) ^ i := by
    rw [hw, hc, InfinitePlace.map_natCast]; push_cast; rfl
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  rw [logHeightFinrankDef_2, hh, max_eq_right h1, Real.log_pow]

private lemma mvpoly_poly_supp_eq_lem_26 {ι : Type} (w : ι → ℕ) (l : ι) : mvpolyPolySuppDef_14 w (X l : MvPolynomial ι ℤ) = w l := by
  simp [mvpolyPolySuppDef_14, MvPolynomial.support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem witt_subspace_le_lem_976 : IsLogPrimeNeZeroPred := by
  intro hH F _ _ ι n s k hn hnk Q' J z u τ q c matrix_eq_zero_lem_168 hq hη hQ hz hu j a ha
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : (0 : ℝ) < polynomialRingsDef_1130 k := by simp only [polynomialRingsDef_1130]; push_cast; linarith
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  obtain ⟨hlo, hhi⟩ := witt_subspace_le_of_prime_lem_16 hH hq (hu j)
  have h1 : 1 ≤ house (z (u j) : F) := (hH F (z (u j)) (z (u j))).1 (hu j)
  have h_step_hyp_59758 : logHeightFinrankDef_2 (z (u j)) = Real.log (house (z (u j) : F)) := by rw [logHeightFinrankDef_2, max_eq_right h1]
  have h_log_le_hyp_274 : (polynomialRingsDef_1234 q (z (u j)) : ℝ) * Real.log q ≤ logHeightFinrankDef_2 (z (u j)) := by
    rw [h_step_hyp_59758, ← Real.log_pow]; exact Real.log_le_log (pow_pos (by exact_mod_cast hq.pos) _) hlo
  have hlt : logHeightFinrankDef_2 (z (u j)) - polynomialRingsDef_1234 q (z (u j)) * Real.log q < Real.log q := by
    rw [h_step_hyp_59758]
    have h2 := Real.log_lt_log (by linarith) hhi
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  obtain ⟨h_log_height_finrank_le_hyp, h_le_hyp_8702, h_le_hyp_10768⟩ := hz (u j)
  rcases ha with rfl | rfl
  · simp only [mvpolyPolyDef_1270, polynomialRingsDef_928, mvpolyPolyDef_390, absAbsDef_16, polynomialRingsDef_220, mvpolyPolyDef_1040, Matrix.cons_val_zero]
    refine ⟨?_, ?_⟩
    · have he : 1 / (4 * (polynomialRingsDef_1130 k : ℝ)) * (polynomialRingsDef_1130 k * J) = J / 4 := by field_simp
      rw [he]; nlinarith
    · calc (Q' : ℝ) * (logHeightFinrankDef_2 (z (u j)) - polynomialRingsDef_1234 q (z (u j)) * Real.log q) ≤ Q' * Real.log q :=
            mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
        _ ≤ polynomialRingsDef_1130 k * J := hQ
  · simp only [mvpolyPolyDef_1270, polynomialRingsDef_928, mvpolyPolyDef_390, absAbsDef_16, polynomialRingsDef_220, mvpolyPolyDef_1040, Matrix.cons_val_one, Matrix.cons_val_zero, mvpoly_poly_supp_eq_lem_26]
    have hR : (0 : ℝ) < polynomialRingsDef_772 n k := by simp only [polynomialRingsDef_772]; push_cast; positivity
    have h_step_hyp_3860 : J / (polynomialRingsDef_772 n k * Real.log q) ≤ mvpolyPolyLogDef_4 n k q J := Nat.le_ceil _
    have h_log_lt_hyp_38 : (mvpolyPolyLogDef_4 n k q J : ℝ) < J / (polynomialRingsDef_772 n k * Real.log q) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h_le_hyp_8318 : (polynomialRingsDef_772 n k : ℝ) * τ (u j) ≤ ackermannBound n k τ (u j) := Nat.le_ceil _
    have log_height_le_lem_26 : J / (polynomialRingsDef_772 n k * Real.log q) * Real.log q = J / polynomialRingsDef_772 n k := by field_simp
    refine ⟨?_, ?_⟩
    · have key : (ackermannBound n k τ (u j) : ℝ) * absDef_50 n k * (polynomialRingsDef_1130 k * J) =
          ackermannBound n k τ (u j) * (J / polynomialRingsDef_772 n k + polynomialRingsDef_600 k * J) := by
        unfold absDef_50; field_simp
      have hb : (mvpolyPolyLogDef_4 n k q J : ℝ) * Real.log q ≤ J / polynomialRingsDef_772 n k + polynomialRingsDef_600 k * J := by
        have := mul_lt_mul_of_pos_right h_log_lt_hyp_38 hlq
        rw [add_mul, log_height_le_lem_26, one_mul] at this; linarith
      rw [key]; push_cast
      rw [mul_comm (mvpolyPolyLogDef_4 n k q J : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    · rw [log_eq_lem_146 hH hq.one_lt.le]
      have h_step_hyp_53892 : τ (u j) * J ≤ ackermannBound n k τ (u j) * (mvpolyPolyLogDef_4 n k q J * Real.log q) := by
        have h3 : J / polynomialRingsDef_772 n k ≤ mvpolyPolyLogDef_4 n k q J * Real.log q := by
          rw [← log_height_le_lem_26]; exact mul_le_mul_of_nonneg_right h_step_hyp_3860 hlq.le
        have h4 : τ (u j) * J = (polynomialRingsDef_772 n k * τ (u j)) * (J / polynomialRingsDef_772 n k) := by field_simp
        rw [h4]
        exact mul_le_mul h_le_hyp_8318 h3 (by positivity) (Nat.cast_nonneg _)
      have hneg : (polynomialRingsDef_1234 q (z (u j)) : ℝ) * Real.log q - ((mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ (u j) : ℕ) : ℝ) * Real.log q ≤ 0 := by
        push_cast; nlinarith
      calc (Q' : ℝ) * ((polynomialRingsDef_1234 q (z (u j)) : ℝ) * Real.log q - ((mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ (u j) : ℕ) : ℝ) * Real.log q)
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        _ ≤ polynomialRingsDef_1130 k * J := by positivity

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
