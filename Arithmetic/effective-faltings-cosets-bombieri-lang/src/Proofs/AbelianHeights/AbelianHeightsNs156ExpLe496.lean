module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg
public import Proofs.WittSubspace.CorollariesWittSubspaceEqPart3

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm

private theorem exp_le_lem_496 (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le
    (Real.exp_one_lt_d9.le.trans (by norm_num)) k

private theorem nat_deg_eq_lem_170 {p : ℚ[X]} {r : ℚ} (hr : r ≠ 0) :
    (p.comp (C r * X)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X r hr, mul_one]

private theorem coeff_nat_deg_exists_of_finrank_lem (g : ℕ) {F : Type} [Field F] [NumberField F]
    (α : F) (hd : finrank ℚ F ≤ g) (hh : ht α ≤ g) :
    ∃ (f : ℤ[X]) (c : ℚ), c ≠ 0 ∧ f.natDegree ≤ g ∧
      (∀ k, |f.coeff k| ≤
        (((3 ^ (g * g) * 3 ^ (g * g)) ^ g * 2 ^ g * (3 ^ (g * g)) ^ g : ℕ) : ℤ)) ∧
      f.map (Int.castRingHom ℚ) = C c * minpoly ℚ α := by
  set N : ℕ := 3 ^ (g * g) with hN
  have h_lt_hyp_842 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
  have diff_on_diff_exists_lem_8 : Height.logHeight₁ α ≤ (g * g : ℕ) := by
    have h₁ : Height.logHeight₁ α ≤ g * finrank ℚ F := (div_le_iff₀ h_lt_hyp_842).1 hh
    have h₂ : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hd
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) g]
  have matrix_linear_eq_lem_5150 : Real.exp (Height.logHeight₁ α) ≤ N := by
    refine (Real.exp_le_exp.2 diff_on_diff_exists_lem_8).trans ?_
    rw [hN]
    exact_mod_cast exp_le_lem_496 (g * g)
  have hH : Height.mulHeight₁ α ≤ N := by
    rwa [Height.logHeight₁_eq_log_mulHeight₁, Real.exp_log (Height.mulHeight₁_pos α)] at matrix_linear_eq_lem_5150
  have h_eq_hyp_5782 (φ : F →+* ℂ) : ‖φ α‖ ≤ N := by
    have h := witt_subspace_eq_lem_1026 F φ α
    rw [ht, mul_div_cancel₀ _ h_lt_hyp_842.ne'] at h
    calc ‖φ α‖ ≤ max 1 ‖φ α‖ := le_max_right _ _
      _ = Real.exp (Real.log (max 1 ‖φ α‖)) :=
        (Real.exp_log (lt_max_of_lt_left one_pos)).symm
      _ ≤ N := (Real.exp_le_exp.2 h).trans matrix_linear_eq_lem_5150
  obtain ⟨n, core_arithmetic_le_lem_1142, h_abs_le_hyp_90, hint⟩ := NumberField.exists_nat_le_mulHeight₁ α
  have hnN : n ≤ N := by exact_mod_cast h_abs_le_hyp_90.trans hH
  set β : F := n * α with hβ
  have h_step_hyp_30804 (φ : F →+* ℂ) : ‖φ β‖ ≤ ((N * N : ℕ) : ℝ) := by
    rw [hβ, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    push_cast
    exact mul_le_mul (by exact_mod_cast hnN) (h_eq_hyp_5782 φ) (norm_nonneg _) (by positivity)
  have h_step_hyp_20628 : minpoly ℚ β = (minpoly ℤ β).map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, algebraMap_int_eq]
  have h_nat_deg_le_hyp_4 : (minpoly ℤ β).natDegree ≤ g := by
    have h := minpoly.natDegree_le (A := ℚ) β
    rw [h_step_hyp_20628, (minpoly.monic hint).natDegree_map] at h
    exact h.trans hd
  have h_le_hyp_2998 : (1 : ℝ) ≤ ((N * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcoeff (k : ℕ) : |(minpoly ℤ β).coeff k| ≤ (((N * N) ^ g * 2 ^ g : ℕ) : ℤ) := by
    have h := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) h_step_hyp_30804 k
    rw [h_step_hyp_20628, coeff_map, max_eq_left h_le_hyp_2998] at h
    have h₀ : ‖((Int.castRingHom ℚ) ((minpoly ℤ β).coeff k) : ℚ)‖ =
        (|(minpoly ℤ β).coeff k| : ℝ) := by
      simp [Int.norm_eq_abs]
    have h₁ : ((N * N : ℕ) : ℝ) ^ finrank ℚ F ≤ ((N * N : ℕ) : ℝ) ^ g :=
      pow_le_pow_right₀ h_le_hyp_2998 hd
    have h₂ : ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hd)
    have h₃ : (|(minpoly ℤ β).coeff k| : ℝ) ≤ ((N * N : ℕ) : ℝ) ^ g * 2 ^ g :=
      h₀ ▸ h.trans (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    exact_mod_cast h₃
  have h_step_hyp_23726 : IsIntegral ℚ α := .of_finite ℚ α
  have h_mem_hyp_3546 : IsIntegral ℚ β := .of_finite ℚ β
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast core_arithmetic_le_lem_1142
  set p : ℚ[X] := (minpoly ℚ β).comp (C (n : ℚ) * X) with hp
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hnq)]
    exact minpoly.ne_zero h_mem_hyp_3546
  have hpα : aeval α p = 0 := by
    rw [hp, aeval_comp, map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_natCast, ← hβ,
      minpoly.aeval]
  have hαβ : (minpoly ℚ β).natDegree ≤ (minpoly ℚ α).natDegree := by
    have polynomial_rings_eq_lem_1442 : (minpoly ℚ α).comp (C (n : ℚ)⁻¹ * X) ≠ 0 := by
      rw [Ne, comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hnq))]
      exact minpoly.ne_zero h_step_hyp_23726
    have h_lt_hyp_1752 : aeval β ((minpoly ℚ α).comp (C (n : ℚ)⁻¹ * X)) = 0 := by
      have hn' : (n : F) ≠ 0 := by exact_mod_cast core_arithmetic_le_lem_1142
      rw [aeval_comp, map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, hβ,
        inv_mul_cancel_left₀ hn', minpoly.aeval]
    have h := natDegree_le_of_dvd (minpoly.dvd ℚ β h_lt_hyp_1752) polynomial_rings_eq_lem_1442
    rwa [nat_deg_eq_lem_170 (inv_ne_zero hnq)] at h
  have h_eq_hyp_1596 : p = C p.leadingCoeff * minpoly ℚ α :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic h_step_hyp_23726)
      (minpoly.dvd ℚ α hpα) (by rw [hp, nat_deg_eq_lem_170 hnq]; exact hαβ)
  refine ⟨(minpoly ℤ β).comp (C (n : ℤ) * X), p.leadingCoeff, leadingCoeff_ne_zero.2 hp0, ?_,
    fun k => ?_, ?_⟩
  · rw [natDegree_comp, natDegree_C_mul_X _ (by exact_mod_cast core_arithmetic_le_lem_1142), mul_one]
    exact h_nat_deg_le_hyp_4
  · rw [comp_C_mul_X_coeff, abs_mul, abs_pow, Nat.abs_cast]
    rcases le_or_gt k (minpoly ℤ β).natDegree with hk | hk
    · have hnk : ((n ^ k : ℕ) : ℤ) ≤ ((N ^ g : ℕ) : ℤ) := by
        exact_mod_cast (Nat.pow_le_pow_left hnN k).trans
          (Nat.pow_le_pow_right hN1 (hk.trans h_nat_deg_le_hyp_4))
      push_cast at hnk hcoeff ⊢
      exact mul_le_mul (hcoeff k) hnk (by positivity) (by positivity)
    · rw [coeff_eq_zero_of_natDegree_lt hk, abs_zero, zero_mul]
      positivity
  · rw [Polynomial.map_comp, ← h_step_hyp_20628, Polynomial.map_mul, map_C, map_X, eq_intCast,
      Int.cast_natCast, ← hp, ← h_eq_hyp_1596]

theorem coeff_eq_lem_302 : IsAbelianHeightsEqPred460 := by
  intro G G' hL g F _ _ α hd hh
  obtain ⟨f, c, hc, IsPolyCoeffNatDegLePred6, hcoeff, mvpoly_poly_coeff_eq_lem_106⟩ := coeff_nat_deg_exists_of_finrank_lem g α hd hh
  have hG := hL.1
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have hgg : g * g ≤ G^[1] g := hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 0 g) (hG.core_arithmetic_le_lem_262 0 g)
  have hN : 3 ^ (g * g) ≤ G^[3] g := hG.artin_galois_le_of_nat_deg_lem h3 (hG.up hgg (by norm_num))
  have hNN : 3 ^ (g * g) * 3 ^ (g * g) ≤ G^[4] g := hG.tensor_liouville_le_lem_8 hN hN
  have hA : (3 ^ (g * g) * 3 ^ (g * g)) ^ g ≤ G^[5] g := hG.artin_galois_le_of_nat_deg_lem hNN (hG.core_arithmetic_le_lem_262 4 g)
  have h2 : 2 ^ g ≤ G^[5] g := hG.up (hG.core_arithmetic_le_lem_770 (hG.core_arithmetic_le_lem_262 0 g)) (by norm_num)
  have hB : (3 ^ (g * g)) ^ g ≤ G^[6] g :=
    hG.up (hG.artin_galois_le_of_nat_deg_lem hN (hG.core_arithmetic_le_lem_262 3 g)) (by norm_num)
  have hM := hL.le (hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 hA h2) hB) (by norm_num)
  refine ⟨f, c, hc, ⟨IsPolyCoeffNatDegLePred6.trans (hL.le (hG.core_arithmetic_le_lem_262 0 g) (by norm_num)), fun k => ?_⟩, mvpoly_poly_coeff_eq_lem_106⟩
  exact (hcoeff k).trans (by exact_mod_cast hM)

end Corollaries.AbelianHeightsNs156
