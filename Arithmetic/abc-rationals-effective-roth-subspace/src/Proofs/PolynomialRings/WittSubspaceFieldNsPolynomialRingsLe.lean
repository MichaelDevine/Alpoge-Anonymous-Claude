import Proofs.WittSubspace.WittSubspaceFieldNsFieldInfPlace16

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2 MvPolynomial PolynomialRingsFieldNs WittSubspaceNs696.PolynomialRingsFieldNs

theorem polynomial_rings_le_lem_1540 : IsWittSubspaceEqPred54 := by
  intro artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 convexMeasureDef_844 cardDef_78 h_step_hyp_16184 h_step_hyp_60154 h_step_hyp_14402 h_abs_hyp_8 N q d t u hN F _ _ hd B diff_det_eq_of_matrix_lem_6 T h_eq_hyp_2504 IsArtinGaloisExistsPred252 y hli c a
      J hc1 norm_le_lem_26
    artin_galois_le_lem_3434 val_fld_6406 h_log_hyp_492 h_step_hyp_30152 hinf hfin hvol matrix_eq_zero_lem_168 h_card_hyp_30 ξ hξ h_step_hyp_50086 h_step_hyp_21378
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (matrixMatrixDef_218 B) := Real.log_nonneg (mvpoly_poly_matrix_le_lem B)
  have h_step_hyp_26740 : 1 ≤ finPlaceDiscrLogDef_2 B := by unfold finPlaceDiscrLogDef_2; linarith
  have h_step_hyp_14410 : Real.log (matrixMatrixDef_218 B) ≤ finPlaceDiscrLogDef_2 B - 1 := by unfold finPlaceDiscrLogDef_2; linarith
  have hY : artinGaloisDef_324 N q d t u + cN N q d t u + mvpoly_poly_eq_lem_1628 N q d t u + 1 ≤ wittSubspaceDef_808 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u := by
    unfold wittSubspaceDef_808; exact Nat.le_mul_of_pos_left _ (by positivity)
  have val_fld_4034 : 4 ≤ wittSubspaceDef_808 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u := by
    unfold wittSubspaceDef_808
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ wittSubspaceDef_808 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u → (k : ℝ) * finPlaceDiscrLogDef_2 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) matrix_eq_zero_lem_168
  have val_fld_6672 : 4 ≤ J := by
    have h_le_hyp_3848 : (4 : ℝ) ≤ wittSubspaceDef_808 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u := by exact_mod_cast val_fld_4034
    nlinarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := convexMeasureDef_844 N q d t u hN F hd B diff_det_eq_of_matrix_lem_6 h_eq_hyp_2504 y hli c J hc1 norm_le_lem_26 hinf
      (hcF _ (by omega))
  obtain ⟨sumDef_606, y', A, M, hF⟩ :=
    cardDef_78 N q d t u hN F hd B diff_det_eq_of_matrix_lem_6 T IsArtinGaloisExistsPred252 y hli a J artin_galois_le_lem_3434 val_fld_6406 h_log_hyp_492 h_step_hyp_30152 hfin hI.prop_fld_1130
        (hcF _ (by omega)) h_card_hyp_30
  obtain ⟨j₁, j₂, combinatoricsGraphDef_306, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    h_step_hyp_16184 N q d t u hN F hd B y hli J hI.prop_fld_1130 (hcF _ (by omega)) ξ hξ h_step_hyp_50086 h_step_hyp_21378
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have core_arithmetic_exists_lem_758 : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have h_le_hyp_3592 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos core_arithmetic_exists_lem_758.le hneg.le
    linarith [hP.h_pos]
  have h_le_hyp_2026 : Arithmetic2.artinGaloisDef M ≤ J := hF.prop_fld_1724.trans (hcF _ (by omega))
  have h_step_hyp_54798 : Arithmetic2.artinGaloisDef M₀ ≤ J := hP.prop_fld_136.trans (hcF _ (by omega))
  have hsize := witt_subspace_prop_of_inf_place_fin_place_lem_24 hN core_arithmetic_eq_lem_3242 h_lt_hyp_1466 hI hF hP
  refine ⟨absSumMatrixDef (t := t) B (infPlaceDef_16 num h_eq_hyp_2504) y ε θ sumDef_606 y' A a' cc gg s₀ t₀,
      infPlaceDef_16 num h_eq_hyp_2504, M, M₀, combinatoricsGraphDef_306, j₁, j₂,
    infPlaceDef_50 num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      IsCoreArithmeticLtPred24 := witt_subspace_le_of_inf_place_lem_24 num hc1 norm_le_lem_26
      hb := h_le_hyp_3592
      core_arithmetic_le_lem_5736 := hP.core_arithmetic_le_lem_5736
      mvpoly_poly_matrix_exists_lem_12 := hP.mvpoly_poly_matrix_exists_lem_12
      norm_lt_of_prime_lem := ?_
      ne := ?_
      small := ?_ }
  · exact witt_subspace_prop_of_matrix_sum_lem_6 (t := t) B (infPlaceDef_16 num h_eq_hyp_2504) y ε θ sumDef_606 y' A a' cc gg s₀ t₀ M M₀ combinatoricsGraphDef_306
        j₁ j₂ hF.prop_fld_1492 hF.sum_prod_mem_fld
      hP.PrimeStruct136 hP.mvpoly_poly_exists_of_finrank_lem_4 hP.ncard_eq_lem_16
  · intro x m
    refine log_exp_le_lem_52 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (coeff_le_of_mvpoly_poly_lem_40 _ m).trans ((polynomial_rings_le_of_matrix_lem_4 hN B
        (infPlaceDef_16 num h_eq_hyp_2504) M M₀ combinatoricsGraphDef_306 hP.core_arithmetic_le_lem_5736 j₁ j₂ x).trans
      ((log_exp_le_of_matrix_lem (by omega) B M M₀).trans (Real.exp_le_exp.2
        (witt_subspace_le_lem_696 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 (by omega) h_step_hyp_26740 h_step_hyp_14410 hF.prop_fld_1724 hP.prop_fld_136))))
  · exact witt_subspace_le_lem_156 hN core_arithmetic_eq_lem_3242 (witt_subspace_le_of_inf_place_lem_24 num hc1 norm_le_lem_26) h_le_hyp_3592 hP.h_le
  · have h_le_hyp_14672 : ∀ n : ℕ, n ≤ polynomialRingsDef_92 N q d t u → (n : ℝ) * J ≤ polynomialRingsDef_92 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_lt_hyp_1466
    obtain ⟨hNB, -, h_step_hyp_38314, -, -, hwB, h_step_hyp_48100⟩ := polynomial_rings_le_lem_664 N q d t u
    have h_deg_hyp_22 : d * coreArithmeticDef_2932 N q d t ≤ polynomialRingsDef_92 N q d t u := by
      have := polynomial_rings_le_lem_480 N q d t u
      have h2 : d * coreArithmeticDef_2932 N q d t ≤ polynomialRingsDef_98 N q d t u * polynomialRingsDef_98 N q d t u := Nat.mul_le_mul h_step_hyp_38314 hwB
      have h3 : polynomialRingsDef_98 N q d t u * polynomialRingsDef_98 N q d t u ≤ polynomialRingsDef_98 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h_le_hyp_7720 : 2 * d * N ≤ polynomialRingsDef_92 N q d t u := by
      have := polynomial_rings_le_lem_480 N q d t u
      have h2 : d * N ≤ polynomialRingsDef_98 N q d t u * polynomialRingsDef_98 N q d t u := Nat.mul_le_mul h_step_hyp_38314 hNB
      have h3 : polynomialRingsDef_98 N q d t u * polynomialRingsDef_98 N q d t u ≤ polynomialRingsDef_98 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : absSumMatrixDef (t := t) B (infPlaceDef_16 num h_eq_hyp_2504) y ε θ sumDef_606 y' A a' cc gg s₀ t₀ (absDef_234 0) =
          (∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ * ∏ g, sumDef_606 g ^ coreArithmeticDef_2922 N q t := rfl
      rw [hz]
      have hφ : WittSubspaceNs70.logHeightFinrankDef_2 ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ * ∏ g, sumDef_606 g ^ coreArithmeticDef_2922 N q t) ≤
          (coreArithmeticDef_2932 N q d t : ℝ) * J :=
        hsize (MatrixLinearNs966.val_exists_lem)
      have h_ne_zero_hyp_1598 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ) ≠ 0 :=
          Algebra.norm_ne_zero_iff.2 hI.core_arithmetic_ne_zero_lem_418
      have hu0 : ∀ g, Algebra.norm ℤ (sumDef_606 g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.core_arithmetic_ne_zero_lem_16 g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ * ∏ g, sumDef_606 g ^ coreArithmeticDef_2922 N q t) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (sumDef_606 g) : ℤ) : ℝ) ^ coreArithmeticDef_2922 N q t := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ) : ℝ)| +
          ∑ g, (coreArithmeticDef_2922 N q t : ℝ) * Real.log |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| ≤
          Arithmetic2.artinGaloisDef (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ * ∏ g, sumDef_606 g ^ coreArithmeticDef_2922 N q t)) := by
        refine le_trans (le_of_eq ?_) (log_abs_ne_zero_lem_10 _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast h_ne_zero_hyp_1598)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, h_step_hyp_60154 N q d t u _ _ _ _ _ J hN core_arithmetic_eq_lem_3242 (by linarith) hvol hI.val_fld_740 hF.wittSubspaceDef_534 hsum⟩
      calc Arithmetic2.artinGaloisDef (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ * ∏ g, sumDef_606 g ^ coreArithmeticDef_2922 N q t))
          ≤ d * WittSubspaceNs70.logHeightFinrankDef_2 ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ * ∏ g, sumDef_606 g ^ coreArithmeticDef_2922 N q t) := (h_abs_hyp_8 d F hd _).1
        _ ≤ d * ((coreArithmeticDef_2932 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * coreArithmeticDef_2932 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_le_hyp_14672 _ h_deg_hyp_22
    | succ j =>
      have hz : absSumMatrixDef (t := t) B (infPlaceDef_16 num h_eq_hyp_2504) y ε θ sumDef_606 y' A a' cc gg s₀ t₀
          (absDef_234 (j + 1)) = cc := rfl
      rw [hz]
      have h_step_hyp_42596 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.val_fld_62
      refine ⟨?_, h_step_hyp_14402 N q d t u h' _ J hN core_arithmetic_eq_lem_3242 (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_ne_zero_lem_10 _)) (j + 1) (by omega) hj⟩
      have h_finrank_le_hyp_132 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_lt_hyp_1466
      calc Arithmetic2.artinGaloisDef (Algebra.norm ℤ cc) ≤ d * WittSubspaceNs70.logHeightFinrankDef_2 cc := (h_abs_hyp_8 d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.prop_fld_624.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_le_hyp_14672 _ h_le_hyp_7720
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.val_fld_6148)
        hP.val_fld_3598) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.core_arithmetic_ne_zero_lem_418
    · exact Algebra.norm_ne_zero_iff.2 hP.prop_fld_1524
    · exact Algebra.norm_ne_zero_iff.2 hP.val_fld_62
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (diff_det_eq_of_matrix_lem_6 f)
  · show Arithmetic2.artinGaloisDef (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ polynomialRingsDef_92 N q d t u * J
    have h1 := WittSubspaceNs696.PolynomialRingsFieldNs.log_abs_le_lem_66
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := WittSubspaceNs696.PolynomialRingsFieldNs.log_abs_le_lem_66
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := WittSubspaceNs696.PolynomialRingsFieldNs.log_abs_le_lem_66
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := WittSubspaceNs696.PolynomialRingsFieldNs.log_abs_le_lem_66
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := WittSubspaceNs696.PolynomialRingsFieldNs.log_abs_le_lem_66 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ))
        (Algebra.norm ℤ gg)
    have core_arithmetic_eq_lem_23628 := WittSubspaceNs696.PolynomialRingsFieldNs.mvpoly_poly_tot_deg_le_lem_210 Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h_finrank_le_hyp_132 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
    obtain ⟨-, -, t2⟩ := witt_subspace_le_lem_934 N q d t
    have mvpoly_poly_eq_lem_1986 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ)) ≤
        d * ((2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 1 + 2 * kappa11 N q d t) * J) := by
      refine (h_abs_hyp_8 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.val_fld_1152.trans ?_) core_arithmetic_exists_lem_828)
      refine mul_le_mul_of_nonneg_right ?_ h_lt_hyp_1466
      nlinarith
    have polynomial_rings_eq_lem_4406 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (h_abs_hyp_8 d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.prop_fld_1372 core_arithmetic_exists_lem_828)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have polynomial_rings_eq_lem_3516 : Arithmetic2.artinGaloisDef (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (h_abs_hyp_8 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.prop_fld_624.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_lt_hyp_1466)) core_arithmetic_exists_lem_828)
    have h_coeff_eq_hyp_4 : Real.log (matrixMatrixDef_218 B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have val_fld_2500 : ∑ f, Arithmetic2.artinGaloisDef (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, Arithmetic2.artinGaloisDef (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (h_abs_hyp_8 d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((det_card_le_of_matrix_lem_10 B f).trans (by
                have := mul_le_mul_of_nonneg_left h_coeff_eq_hyp_4 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) core_arithmetic_exists_lem_828)
        _ = _ := by simp
    have h_le_hyp_3118 : (d : ℝ) * (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ polynomialRingsDef_92 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (witt_subspace_le_lem_764 N q d t u)
      have e : ((d * (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d :
              ℝ) * (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 1 + 2 * kappa11 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right h_le_hyp_3118 h_lt_hyp_1466
    linarith only [h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, val_fld_2500, h_le_hyp_2026, h_step_hyp_54798, e1, e2]

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
