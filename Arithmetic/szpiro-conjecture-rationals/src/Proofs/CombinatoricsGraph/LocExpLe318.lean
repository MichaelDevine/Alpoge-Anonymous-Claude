module
public import Proofs.ArtinGalois.LocTensorLiouvilleUltra

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial

theorem exp_le_lem_318 {t : ℝ} (ht : 0 ≤ t) : Real.exp t + 1 ≤ Real.exp (t + 1) := by
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  rw [Real.exp_add]; nlinarith

theorem fin_place_padic_norm_exp_le_lem (n : ℕ) : (n : ℝ) ≤ Real.exp n := by
  have := Real.add_one_le_exp (n : ℝ); linarith

theorem matrix_linear_le_of_exp_abs_lem_2 {x : ℤ} {A : ℝ} (hA : 0 ≤ A) (h : |(x : ℝ)| ≤ Real.exp A) : artinGaloisDef x ≤ A := by
  show Real.log (max 1 |(x : ℝ)|) ≤ A
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hA) h

theorem card_coeff_norm_le_lem_2 {ι : Type} (s : Finset ι) (z : ι → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ j, ‖z j‖ ≤ R) : ∀ k, ‖(∏ j ∈ s, (X - C (z j))).coeff k‖ ≤ (1 + R) ^ s.card := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro k
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  · intro a s ha ih k
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, mul_comm (X - C (z a))]
    have hA : 0 ≤ (1 + R) ^ s.card := pow_nonneg (by linarith) _
    rcases k with _ | k
    · rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      exact (mul_le_mul (ih 0) (hz a) (norm_nonneg _) hA).trans (by nlinarith)
    · rw [coeff_mul_X_sub_C]
      calc ‖(∏ j ∈ s, (X - C (z j))).coeff k - (∏ j ∈ s, (X - C (z j))).coeff (k + 1) * z a‖
          ≤ ‖(∏ j ∈ s, (X - C (z j))).coeff k‖ + ‖(∏ j ∈ s, (X - C (z j))).coeff (k + 1)‖ * ‖z a‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ (1 + R) ^ s.card + (1 + R) ^ s.card * R := by
            gcongr
            all_goals first | exact ih _ | exact hz a
        _ = (1 + R) ^ s.card * (1 + R) := by ring

def IsCoeffSumLtPred4 (n : ℕ) (r : ℕ → ℚ) : ℚ[X] := ∑ k ∈ Finset.range n, monomial k (r k)

theorem coeff_lt_lem_70 (n : ℕ) (r : ℕ → ℚ) (k : ℕ) :
    (IsCoeffSumLtPred4 n r).coeff k = if k < n then r k else 0 := by
  simp [IsCoeffSumLtPred4, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]

theorem coeff_deg_sum_lt_lem_4 (n : ℕ) (r : ℕ → ℚ) : (IsCoeffSumLtPred4 n r).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_lt_lem_70, if_neg (by omega)]

theorem sum_mem_lem_1956 {L : Type} [Field L] [CharZero L] (τ : L →+* ℂ) (n : ℕ) (r : ℕ → ℚ) (x : L) :
    τ (aeval x (IsCoeffSumLtPred4 n r)) = ∑ k ∈ Finset.range n, ((r k : ℚ) : ℂ) * τ x ^ k := by
  simp [IsCoeffSumLtPred4, map_sum, aeval_monomial, map_mul, map_pow, eq_ratCast, map_ratCast]


theorem combinatorics_graph_eq_lem_2368 : ExpCardDegStruct := by
  classical
  intro L _ _ ι _ Φ τ B N y hB hN hconj supp_coeff_le_of_mvpoly_poly_lem_80 hsep
  set n := Fintype.card ι with hn
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_le_hyp_1628 : 0 ≤ B * n := mul_nonneg hB core_arithmetic_le_lem_1142
  have hh : 0 ≤ N + 6 * (n : ℝ) * (B + 2) := add_nonneg hN (mul_nonneg (by positivity) (by linarith))
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · refine ⟨0, by rw [degree_zero]; exact WithBot.bot_lt_coe _, ⟨1, one_pos, by simpa using hh, fun k =>
      ⟨0, by simp, by simpa [artinGaloisDef] using hh⟩⟩, fun i => ?_⟩
    exact ((Fintype.card_eq_zero_iff.mp h0).false i).elim
  set z : ι → ℂ := fun i => τ (Φ.ρ i) with h_step_hyp_5108
  have hz : ∀ i, ‖z i‖ ≤ Real.exp B := fun i => (supp_coeff_le_of_mvpoly_poly_lem_80 i).1
  have h_step_hyp_61926 : ∀ i j, i ≠ j → Real.exp (-B) ≤ ‖z i - z j‖ := by
    intro i j h; simpa [h_step_hyp_5108, map_sub] using hsep i j h
  have h_prod_mem_hyp_16 : ∀ i, ∏ j ∈ Finset.univ.erase i, (z i - z j) ≠ 0 := by
    intro i
    rw [Finset.prod_ne_zero_iff]
    intro j hj h0
    have := h_step_hyp_61926 i j (Finset.ne_of_mem_erase hj).symm
    rw [h0, norm_zero] at this
    exact absurd this (not_le.mpr (Real.exp_pos _))
  set c : ι → ℂ := fun i => (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹ with h_step_hyp_53444
  set P : ℂ[X] := ∑ i, C (y i * c i) * ∏ j ∈ Finset.univ.erase i, (X - C (z j)) with h_step_hyp_50862
  have heval : ∀ m, P.eval (z m) = y m := by
    intro m
    simp only [h_step_hyp_50862, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [Finset.sum_eq_single m]
    · rw [h_step_hyp_53444]; dsimp only
      rw [mul_assoc, inv_mul_cancel₀ (h_prod_mem_hyp_16 m), mul_one]
    · intro i _ core_arithmetic_eq_of_has_deriv_lem
      rw [Finset.prod_eq_zero (i := m) (Finset.mem_erase.mpr ⟨core_arithmetic_eq_of_has_deriv_lem.symm, Finset.mem_univ _⟩) (sub_self _),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ m) h
  have IsPolyCoeffNatDegLePred6 : P.natDegree < n := by
    have : P.natDegree ≤ n - 1 := by
      rw [h_step_hyp_50862]
      apply natDegree_sum_le_of_forall_le
      intro i _
      refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hn, le_refl]
    omega
  have h_coeff_sum_mem_hyp : ∀ m, ∑ k ∈ Finset.range n, P.coeff k * z m ^ k = y m := by
    intro m; rw [← eval_eq_sum_range' IsPolyCoeffNatDegLePred6]; exact heval m
  have hc : ∀ i, ‖c i‖ ≤ Real.exp B ^ n := by
    intro i
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : Real.exp (-B) ^ (Finset.univ.erase i).card ≤ ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        (fun j hj => h_step_hyp_61926 i j (Finset.ne_of_mem_erase hj).symm)
    rw [h_step_hyp_53444]; dsimp only
    rw [norm_inv, norm_prod]
    calc (∏ j ∈ Finset.univ.erase i, ‖z i - z j‖)⁻¹ ≤ (Real.exp (-B) ^ (Finset.univ.erase i).card)⁻¹ :=
          inv_anti₀ (by positivity) polynomial_rings_le_of_mvpoly_poly_lem_152
      _ = Real.exp B ^ (Finset.univ.erase i).card := by rw [Real.exp_neg, inv_pow, inv_inv]
      _ ≤ Real.exp B ^ n := pow_le_pow_right₀ (Real.one_le_exp hB) (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
  have h_step_hyp_40776 : ∀ k, ‖P.coeff k‖ ≤ Real.exp (2 * B * n + 3 * n + 1) := by
    intro k
    have h_abs_hyp_36 : ∀ i ∈ Finset.univ, ‖y i * c i * (∏ j ∈ Finset.univ.erase i, (X - C (z j))).coeff k‖ ≤
        2 * n * Real.exp B ^ n * (1 + Real.exp B) ^ n := by
      intro i _
      rw [norm_mul, norm_mul]
      have h3 := card_coeff_norm_le_lem_2 (Finset.univ.erase i) z (Real.exp_pos B).le hz k
      have h4 : (1 + Real.exp B) ^ (Finset.univ.erase i).card ≤ (1 + Real.exp B) ^ n :=
        pow_le_pow_right₀ (by linarith [Real.exp_pos B]) (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
      gcongr
      · exact (supp_coeff_le_of_mvpoly_poly_lem_80 i).2
      · exact hc i
      · exact h3.trans h4
    have hsum : ‖∑ i, y i * c i * (∏ j ∈ Finset.univ.erase i, (X - C (z j))).coeff k‖ ≤
        Finset.univ.card • (2 * n * Real.exp B ^ n * (1 + Real.exp B) ^ n) :=
      (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ h_abs_hyp_36)
    rw [h_step_hyp_50862, finset_sum_coeff]
    simp only [coeff_C_mul]
    refine hsum.trans ?_
    simp only [nsmul_eq_mul, Finset.card_univ, ← hn]
    have e1 : (2 * n : ℝ) ≤ Real.exp (n + 1) := by
      rw [Real.exp_add]; nlinarith [fin_place_padic_norm_exp_le_lem n, Real.add_one_le_exp (1 : ℝ), Real.exp_pos (n : ℝ)]
    have e2 : (1 + Real.exp B) ^ n ≤ Real.exp (B + 1) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [exp_le_lem_318 hB]) n
    calc (n : ℝ) * (2 * n * Real.exp B ^ n * (1 + Real.exp B) ^ n)
        ≤ Real.exp n * (Real.exp (n + 1) * Real.exp B ^ n * Real.exp (B + 1) ^ n) := by
          gcongr
          all_goals first | exact fin_place_padic_norm_exp_le_lem n | exact e1 | exact e2 | linarith [exp_le_lem_318 hB]
      _ = Real.exp (2 * B * n + 3 * n + 1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
  set q : ℕ → ℝ := fun k => (P.coeff k).re
  have hq : ∀ k, |q k| ≤ Real.exp (2 * B * n + 3 * n + 1) := fun k =>
    (Complex.abs_re_le_norm _).trans (h_step_hyp_40776 k)
  have h_eq_hyp_6764 : ∀ m, ∑ k ∈ Finset.range n, ((q k : ℝ) : ℂ) * z m ^ k = y m := by
    intro m
    obtain ⟨m', hz', hy'⟩ := hconj m
    have h2 : ∑ k ∈ Finset.range n, starRingEnd ℂ (P.coeff k) * z m ^ k = y m := by
      have h := congrArg (starRingEnd ℂ) (h_coeff_sum_mem_hyp m')
      rw [map_sum] at h
      have h_step_hyp_31188 : z m' = starRingEnd ℂ (z m) := hz'
      simp only [map_mul, map_pow, h_step_hyp_31188, Complex.conj_conj] at h
      rw [h, hy', Complex.conj_conj]
    have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ k, ((q k : ℝ) : ℂ) = (P.coeff k + starRingEnd ℂ (P.coeff k)) / 2 := fun k =>
      Complex.re_eq_add_conj _
    simp only [core_arithmetic_eq_of_has_deriv_lem_2, add_div, add_mul, Finset.sum_add_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [h_coeff_sum_mem_hyp m, h2]; ring
  set M : ℕ := ⌈Real.exp (N + B * n + n)⌉₊
  have hM1 : Real.exp (N + B * n + n) ≤ M := Nat.le_ceil _
  have h_lt_hyp_2154 : (0 : ℝ) < M := lt_of_lt_of_le (Real.exp_pos _) hM1
  have matrix_linear_exists_lem_1318 : 0 ≤ N + B * n + n := by linarith
  have h_step_hyp_39898 : (M : ℝ) ≤ Real.exp (N + B * n + n + 1) :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans (exp_le_lem_318 matrix_linear_exists_lem_1318)
  set r : ℕ → ℚ := fun k => (⌊(M : ℝ) * q k⌋ : ℚ) / M with h_step_hyp_22344
  refine ⟨IsCoeffSumLtPred4 n r, coeff_deg_sum_lt_lem_4 n r, ⟨M, by exact_mod_cast h_lt_hyp_2154, ?_, fun k => ?_⟩, fun m => ?_⟩
  · rw [Real.log_le_iff_le_exp h_lt_hyp_2154]
    refine h_step_hyp_39898.trans (Real.exp_le_exp.mpr ?_)
    have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    linarith
  · rw [coeff_lt_lem_70]
    split_ifs with hk
    · refine ⟨⌊(M : ℝ) * q k⌋, rfl, ?_⟩
      have hA : 0 ≤ N + 3 * B * n + 4 * n + 3 := by linarith
      refine (matrix_linear_le_of_exp_abs_lem_2 hA ?_).trans ?_
      · have f1 := Int.floor_le ((M : ℝ) * q k)
        have f2 := Int.sub_one_lt_floor ((M : ℝ) * q k)
        have hMq : |(M : ℝ) * q k| ≤ Real.exp (N + B * n + n + 1) * Real.exp (2 * B * n + 3 * n + 1) := by
          rw [abs_mul, abs_of_pos h_lt_hyp_2154]
          exact mul_le_mul h_step_hyp_39898 (hq k) (abs_nonneg _) (Real.exp_pos _).le
        have hs : 0 ≤ N + 3 * B * n + 4 * n + 2 := by linarith
        have hsum : Real.exp (N + B * n + n + 1) * Real.exp (2 * B * n + 3 * n + 1) + 1 ≤
            Real.exp (N + 3 * B * n + 4 * n + 3) := by
          rw [← Real.exp_add]
          have e : N + B * n + n + 1 + (2 * B * n + 3 * n + 1) = N + 3 * B * n + 4 * n + 2 := by ring
          have e' : N + 3 * B * n + 4 * n + 3 = N + 3 * B * n + 4 * n + 2 + 1 := by ring
          rw [e, e']; exact exp_le_lem_318 hs
        obtain ⟨l1, sqrtNormIntegralDef⟩ := abs_le.mp hMq
        rw [abs_le]; constructor <;> linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        linarith
    · exact ⟨0, by simp, by simpa [artinGaloisDef] using hh⟩
  · rw [sum_mem_lem_1956, ← h_eq_hyp_6764 m, ← Finset.sum_sub_distrib]
    have hd : ∀ k, ‖((r k : ℚ) : ℂ) - ((q k : ℝ) : ℂ)‖ ≤ 1 / M := by
      intro k
      have e : ((r k : ℚ) : ℂ) - ((q k : ℝ) : ℂ) = ((((⌊(M : ℝ) * q k⌋ : ℝ) - M * q k) / M : ℝ) : ℂ) := by
        have prop_fld_1538 : (M : ℂ) ≠ 0 := by exact_mod_cast h_lt_hyp_2154.ne'
        rw [h_step_hyp_22344]; dsimp only; push_cast; rw [sub_div, mul_div_cancel_left₀ _ prop_fld_1538]
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h_lt_hyp_2154]
      gcongr
      have f1 := Int.floor_le ((M : ℝ) * q k)
      have f2 := Int.sub_one_lt_floor ((M : ℝ) * q k)
      rw [abs_le]; constructor <;> linarith
    have h_abs_hyp_36 : ∀ k ∈ Finset.range n, ‖((r k : ℚ) : ℂ) * τ (Φ.ρ m) ^ k - ((q k : ℝ) : ℂ) * z m ^ k‖ ≤
        1 / M * Real.exp B ^ n := by
      intro k hk
      rw [← sub_mul, norm_mul, norm_pow]
      have hk' : k ≤ n := (Finset.mem_range.mp hk).le
      exact mul_le_mul (hd k) ((pow_le_pow_left₀ (norm_nonneg _) (hz m) k).trans
        (pow_le_pow_right₀ (Real.one_le_exp hB) hk')) (by positivity) (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h_abs_hyp_36).trans ?_)
    rw [nsmul_eq_mul, Finset.card_range, ← Real.exp_nat_mul]
    rw [show (n : ℝ) * (1 / M * Real.exp (n * B)) = n * Real.exp (n * B) / M by ring, div_le_iff₀ h_lt_hyp_2154]
    calc (n : ℝ) * Real.exp (n * B) ≤ Real.exp n * Real.exp (n * B) := by
          gcongr; exact fin_place_padic_norm_exp_le_lem n
      _ = Real.exp (-N) * Real.exp (N + B * n + n) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-N) * M := by gcongr

end Arithmetic2.WittSubspaceWeightNs10.Loc
