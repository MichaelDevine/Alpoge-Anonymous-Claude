module
public import Proofs.WittSubspace.Subspace2FinPlaceFin
public import Proofs.CoreArithmetic.Subspace2Kappa32

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Finset

private theorem log_height_log_le_lem_4 (m : ℕ) : Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 h : (0 : ℝ) < m)
    linarith

private theorem log_le_lem_592 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
  rw [Real.log_pow] at h2
  calc Real.log (m.factorial : ℝ) ≤ m * Real.log m := h2
    _ ≤ m * m := mul_le_mul_of_nonneg_left (log_height_log_le_lem_4 m) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 := by ring

private theorem witt_subspace_le_lem_1028 (n R d : ℕ) :
    5 * d * n ^ 2 + d ^ 2 * n ^ 2 ≤ kappa34 n R d ∧ d * n ≤ kappa34 n R d ∧
      n ≤ kappa34 n R d ∧
      (d * d + d * R ^ n) * n ^ 2 + d * n ^ 2 ≤ kappa34 n R d ∧
      (d * d + d * R ^ n) * n ≤ kappa34 n R d := by
  set X := R ^ n with hX
  set Q := (n + 1) ^ 2 * (d + 1) ^ 2 * (X + d + 2) with hQ
  have hC : kappa34 n R d = 6 * Q := rfl
  have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1 : n ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (n + 1))
  have core_arithmetic_eq_lem_3242 : d ≤ (d + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (d + 1))
  have h_step_hyp_19662 : d * (d + X + 1) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul core_arithmetic_eq_lem_3242 (by omega)
  have h_step_hyp_53354 : d * (d + X) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul core_arithmetic_eq_lem_3242 (by omega)
  have h_le_hyp_10114 : d * (d + 5) ≤ 6 * (d + 1) ^ 2 := by
    calc d * (d + 5) ≤ (d + 1) * (6 * (d + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (d + 1) ^ 2 := by ring
  have hd : d ≤ (d + 1) ^ 2 * (X + d + 2) :=
    le_trans core_arithmetic_eq_lem_3242 (Nat.le_mul_of_pos_right _ (by omega))
  have h_step_hyp_9322 : (n + 1) ^ 2 * (d + 1) ^ 2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 5 * d * n ^ 2 + d ^ 2 * n ^ 2 = (d * (d + 5)) * n ^ 2 := by ring
      _ ≤ (6 * (d + 1) ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul h_le_hyp_10114 hn2
      _ = 6 * ((n + 1) ^ 2 * (d + 1) ^ 2) := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left _ h_step_hyp_9322
      _ = _ := hC.symm
  · calc d * n ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hd hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc n ≤ (n + 1) ^ 2 := hn1
      _ ≤ (n + 1) ^ 2 * ((d + 1) ^ 2 * (X + d + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n ^ 2 + d * n ^ 2 = (d * (d + X + 1)) * n ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul h_step_hyp_19662 hn2
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n = (d * (d + X)) * n := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul h_step_hyp_53354 hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm

theorem discr_log_abs_le_lem_6 (hP : IsMatrixNormSumExistsPred2) : IsInfPlaceFinPlaceFinrankLePred2 kappa34 := by
  intro n R d K _ _ hd L h₁ hL hh T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF a b x lam hS
  have h_log_abs_le_hyp_18 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hs1 : 1 ≤ finPlaceDiscrLogDef K h₁ := by unfold finPlaceDiscrLogDef; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b = 0 := by simp [infPlaceSubmoduleLogDef]
    rw [hV]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.log_one, mul_zero, add_zero,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_hyp_19580 : ∀ w, ((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (h_eq_hyp_2504 w i) j)).mp (hF.1 w))).ne_zero
  have val_fld_4140 := witt_subspace_lt_of_inf_place_fin_place_lem _ a b x lam hS h_step_hyp_19580
  have h_lt_hyp_200 : 0 < ∏ j, lam j := prod_pos fun j _ => val_fld_4140 j
  have h_le_hyp_1950 : ∀ v : FinitePlace K, 0 < finPlaceIdealNormIdealDef v := fun v => lt_trans one_pos (prime_spectrum_fin_place_ideal_exists_lem v)
  have h_prod_lt_hyp_8 : 0 < ∏ v ∈ T, ∏ i, finPlaceIdealNormIdealDef v ^ a v i :=
    prod_pos fun v _ => prod_pos fun i _ => pow_pos (h_le_hyp_1950 v) _
  have h_log_hyp_566 : Real.log (∏ v ∈ T, ∏ i, finPlaceIdealNormIdealDef v ^ a v i) =
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finPlaceIdealNormIdealDef v) := by
    rw [Real.log_prod fun v _ => (prod_pos fun i _ => pow_pos (h_le_hyp_1950 v) _).ne']
    refine sum_congr rfl fun v _ => ?_
    rw [Real.log_prod fun i _ => (pow_pos (h_le_hyp_1950 v) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have hV : infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
        Real.log (∏ v ∈ T, ∏ i, finPlaceIdealNormIdealDef v ^ a v i) := by
    rw [h_log_hyp_566]; rfl
  have h_step_hyp_52434 := inf_place_finrank_le_of_fin_place_lem_2 (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b x lam hS
  have h_lt_hyp_1750 := inf_place_finrank_le_of_fin_place_lem_8 L h₁ hL hh T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF
  rw [hd] at h_step_hyp_52434 h_lt_hyp_1750
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h_prod_le_hyp_4 : ∏ v ∈ T, ∏ i, finPlaceIdealNormIdealDef v ^ a v i ≤
      ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
        ((n.factorial : ℝ) ^ d * Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
          (∏ j, lam j) ^ d) := by
    calc ∏ v ∈ T, ∏ i, finPlaceIdealNormIdealDef v ^ a v i ≤
          (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).inf w).det ^ w.mult) *
              ∏ v ∈ T, v ((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).fin v).det)) *
            ∏ v ∈ T, ∏ i, finPlaceIdealNormIdealDef v ^ a v i := le_mul_of_one_le_left h_prod_lt_hyp_8.le h_lt_hyp_1750
      _ = ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).inf w).det ^ w.mult) *
              (∏ v ∈ T, v ((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).fin v).det) *
              ∏ v ∈ T, ∏ i, finPlaceIdealNormIdealDef v ^ a v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_hyp_52434
            (pow_nonneg (mul_nonneg hF0.le (Real.exp_pos _).le) _)
  have h_step_hyp_48564 := inf_place_finrank_le_of_fin_place_lem hP (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) a b x lam hS h_step_hyp_19580
    (fun v _ i j => (hL _ _).1) (fun w i j => (hL _ _).2) hn
  rw [hd] at h_step_hyp_48564
  set P := ∏ j, lam j with h_step_hyp_50862
  set NT := ∏ v ∈ T, ∏ i, finPlaceIdealNormIdealDef v ^ a v i with h_step_hyp_27908
  set MatrixLinearNs1520 := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i with h_nat_deg_hyp_62
  set CoreArithmeticNs2332 := Real.log |(discr K : ℝ)| with h_le_hyp_1704
  set F := (n.factorial : ℝ) with h_step_hyp_33128
  set MatrixLinearNs1188 := F * Real.exp (n * h₁) with h_log_height_le_hyp_16
  set c0 : ℝ := 2 * n * 2 ^ n with h_step_hyp_19716
  set CoreArithmeticNs1898 := ((d * n).factorial : ℝ) with h_step_hyp_37894
  set CoreArithmeticNs4008 := (2 * n * Real.exp h₁) ^ (d * n) with h_step_hyp_28652
  set MatrixLinearNs1734 := Real.sqrt |(discr K : ℝ)| ^ n with h_step_hyp_56084
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2n : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  have hc0 : 0 < c0 := mul_pos h2n (pow_pos two_pos n)
  have hFa : 0 < CoreArithmeticNs1898 := by rw [h_step_hyp_37894]; exact_mod_cast Nat.factorial_pos _
  have h_eq_hyp_2620 : 0 < CoreArithmeticNs4008 := pow_pos (mul_pos h2n (Real.exp_pos _)) _
  have hsq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast NumberField.discr_ne_zero (K := K)))
  have h_ideal_hyp_96 : 0 < MatrixLinearNs1734 := pow_pos hsq n
  have h_lt_hyp_1684 : 0 < MatrixLinearNs1188 := mul_pos hF0 (Real.exp_pos _)
  have mvpoly_poly_ideal_exists_lem_42 : P ^ d / (c0 ^ n) ^ d ≤ Real.exp (-MatrixLinearNs1520) * (CoreArithmeticNs1898 * CoreArithmeticNs4008) * (NT * MatrixLinearNs1734) := by
    have h := h_step_hyp_48564
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow] at h
    exact h
  have h_step_hyp_43134 : P ^ d ≤ (c0 ^ n) ^ d * (Real.exp (-MatrixLinearNs1520) * (CoreArithmeticNs1898 * CoreArithmeticNs4008) * (NT * MatrixLinearNs1734)) := by
    rwa [div_le_iff₀ (pow_pos (pow_pos hc0 n) d), mul_comm] at mvpoly_poly_ideal_exists_lem_42
  have hR1 : 0 < Real.exp (-MatrixLinearNs1520) * (CoreArithmeticNs1898 * CoreArithmeticNs4008) := mul_pos (Real.exp_pos _) (mul_pos hFa h_eq_hyp_2620)
  have h_le_hyp_668 : 0 < NT * MatrixLinearNs1734 := mul_pos h_prod_lt_hyp_8 h_ideal_hyp_96
  have h_step_hyp_37910 : Real.log ((c0 ^ n) ^ d * (Real.exp (-MatrixLinearNs1520) * (CoreArithmeticNs1898 * CoreArithmeticNs4008) * (NT * MatrixLinearNs1734))) =
      Real.log ((c0 ^ n) ^ d) + -MatrixLinearNs1520 + Real.log CoreArithmeticNs1898 + Real.log CoreArithmeticNs4008 + Real.log NT + Real.log MatrixLinearNs1734 := by
    rw [Real.log_mul (pow_pos (pow_pos hc0 n) d).ne' (mul_pos hR1 h_le_hyp_668).ne',
      Real.log_mul hR1.ne' h_le_hyp_668.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos hFa h_eq_hyp_2620).ne',
      Real.log_exp, Real.log_mul hFa.ne' h_eq_hyp_2620.ne', Real.log_mul h_prod_lt_hyp_8.ne' h_ideal_hyp_96.ne']
    ring
  have h_log_hyp_308 : Real.log ((c0 ^ n) ^ d) = ((n : ℝ) * d) * Real.log c0 := by
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have h_log_hyp_468 : Real.log CoreArithmeticNs4008 = ((d : ℝ) * n) * (Real.log (2 * n) + h₁) := by
    rw [h_step_hyp_28652, Real.log_pow, Real.log_mul h2n.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have h_log_hyp_496 : Real.log MatrixLinearNs1734 = n * (CoreArithmeticNs2332 / 2) := by
    rw [h_step_hyp_56084, Real.log_pow, Real.log_sqrt (abs_nonneg _)]
  have h_log_eq_hyp_48 := Real.log_le_log (pow_pos h_lt_hyp_200 d) h_step_hyp_43134
  rw [Real.log_pow, h_step_hyp_37910, h_log_hyp_308, h_log_hyp_468, h_log_hyp_496] at h_log_eq_hyp_48
  have val_fld_5668 : 0 < F ^ d * Real.exp MatrixLinearNs1520 := mul_pos (pow_pos hF0 d) (Real.exp_pos _)
  have hL2 : 0 < F ^ d * Real.exp MatrixLinearNs1520 * P ^ d := mul_pos val_fld_5668 (pow_pos h_lt_hyp_200 d)
  have h_lt_hyp_1846 := Real.log_le_log h_prod_lt_hyp_8 h_prod_le_hyp_4
  rw [Real.log_mul (pow_pos h_lt_hyp_1684 _).ne' hL2.ne', Real.log_pow, Real.log_mul val_fld_5668.ne'
      (pow_pos h_lt_hyp_200 d).ne', Real.log_mul (pow_pos hF0 d).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow, h_log_height_le_hyp_16, Real.log_mul hF0.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h_lt_hyp_1846
  push_cast at h_lt_hyp_1846
  have h_eq_hyp_8118 : Real.log F ≤ (n : ℝ) ^ 2 := log_le_lem_592 n
  have h_log_le_hyp_194 : Real.log CoreArithmeticNs1898 ≤ ((d : ℝ) * n) ^ 2 := by
    have := log_le_lem_592 (d * n)
    push_cast at this
    exact this
  have h_le_hyp_5980 : Real.log (2 * n) ≤ 2 * n := by
    have := log_height_log_le_lem_4 (2 * n)
    push_cast at this
    exact this
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_log_le_hyp_1216 : Real.log c0 ≤ 3 * n := by
    rw [h_step_hyp_19716, Real.log_mul h2n.ne' (pow_pos two_pos n).ne', Real.log_pow]
    have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 hnn
    linarith
  obtain ⟨matrix_linear_prop_lem_860, artin_galois_exists_lem_488, qc, core_arithmetic_eq_lem_23704, polynomial_rings_eq_lem_5644⟩ := witt_subspace_le_lem_1028 n R d
  set ArtinGaloisNs842 : ℝ := (kappa34 n R d : ℝ) with h_mem_hyp_258
  have mvpoly_poly_tot_deg_exists_lem_18 : (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) ≤ ArtinGaloisNs842 := by rw [h_mem_hyp_258]; exact_mod_cast matrix_linear_prop_lem_860
  have IsCoreArithmeticEqPred2272 : ((d : ℝ) * n) ≤ ArtinGaloisNs842 := by rw [h_mem_hyp_258]; exact_mod_cast artin_galois_exists_lem_488
  have rc : (n : ℝ) ≤ ArtinGaloisNs842 := by rw [h_mem_hyp_258]; exact_mod_cast qc
  have matrix_linear_exists_lem_470 : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n ^ 2 + d * n ^ 2 : ℝ) ≤ ArtinGaloisNs842 := by
    rw [h_mem_hyp_258]; exact_mod_cast core_arithmetic_eq_lem_23704
  have re : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n : ℝ) ≤ ArtinGaloisNs842 := by rw [h_mem_hyp_258]; exact_mod_cast polynomial_rings_eq_lem_5644
  have val_fld_5594 : 0 ≤ ArtinGaloisNs842 := Nat.cast_nonneg _
  have hCs : ArtinGaloisNs842 * (1 + h₁ + CoreArithmeticNs2332) = ArtinGaloisNs842 + ArtinGaloisNs842 * h₁ + ArtinGaloisNs842 * CoreArithmeticNs2332 := by ring
  have h_le_hyp_4396 : 0 ≤ ArtinGaloisNs842 * CoreArithmeticNs2332 := mul_nonneg val_fld_5594 h_log_abs_le_hyp_18
  rw [hV]
  unfold finPlaceDiscrLogDef
  rw [← h_le_hyp_1704, abs_le]
  constructor
  ·
    set SchemesCurvesNs794 : ℝ := (d : ℝ) * d + d * (R : ℝ) ^ n with h_step_hyp_59776
    have linear_recurrence_eq_lem_486 : -(d * Real.log P + (MatrixLinearNs1520 - Real.log NT)) ≤
        SchemesCurvesNs794 * (Real.log F + n * h₁) + d * Real.log F := by linarith
    have linear_recurrence_eq_lem_500 : SchemesCurvesNs794 * (Real.log F + n * h₁) + d * Real.log F ≤
        (SchemesCurvesNs794 * n ^ 2 + d * n ^ 2) + (SchemesCurvesNs794 * n) * h₁ := by
      have e1 : SchemesCurvesNs794 * Real.log F ≤ SchemesCurvesNs794 * n ^ 2 := mul_le_mul_of_nonneg_left h_eq_hyp_8118 (by positivity)
      have e2 : (d : ℝ) * Real.log F ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left h_eq_hyp_8118 hdn
      have matrix_linear_eq_lem_9940 : SchemesCurvesNs794 * (Real.log F + n * h₁) = SchemesCurvesNs794 * Real.log F + (SchemesCurvesNs794 * n) * h₁ := by ring
      linarith
    have linear_recurrence_eq_lem_320 : (SchemesCurvesNs794 * n ^ 2 + d * n ^ 2) + (SchemesCurvesNs794 * n) * h₁ ≤ ArtinGaloisNs842 + ArtinGaloisNs842 * h₁ := by
      have matrix_linear_eq_lem_662 : (SchemesCurvesNs794 * n) * h₁ ≤ ArtinGaloisNs842 * h₁ := mul_le_mul_of_nonneg_right re hh
      linarith
    linarith
  ·
    have linear_recurrence_eq_lem_486 : (d : ℝ) * Real.log P + (MatrixLinearNs1520 - Real.log NT) ≤ ((n : ℝ) * d) * Real.log c0 +
        Real.log CoreArithmeticNs1898 + ((d : ℝ) * n) * (Real.log (2 * n) + h₁) + n * (CoreArithmeticNs2332 / 2) := by linarith
    have e1 : ((n : ℝ) * d) * Real.log c0 ≤ ((n : ℝ) * d) * (3 * n) :=
      mul_le_mul_of_nonneg_left h_log_le_hyp_1216 (mul_nonneg hnn hdn)
    have e2 : ((d : ℝ) * n) * (Real.log (2 * n) + h₁) ≤ ((d : ℝ) * n) * (2 * n + h₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdn hnn)
    have matrix_linear_eq_lem_9940 : ((n : ℝ) * d) * (3 * n) + ((d : ℝ) * n) ^ 2 + ((d : ℝ) * n) * (2 * n + h₁) =
        (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) + ((d : ℝ) * n) * h₁ := by ring
    have matrix_linear_eq_lem_662 : ((d : ℝ) * n) * h₁ ≤ ArtinGaloisNs842 * h₁ := mul_le_mul_of_nonneg_right IsCoreArithmeticEqPred2272 hh
    have matrix_linear_eq_lem_8308 : (n : ℝ) * (CoreArithmeticNs2332 / 2) ≤ ArtinGaloisNs842 * CoreArithmeticNs2332 := by
      have : (n : ℝ) * CoreArithmeticNs2332 ≤ ArtinGaloisNs842 * CoreArithmeticNs2332 := mul_le_mul_of_nonneg_right rc h_log_abs_le_hyp_18
      have : (0 : ℝ) ≤ n * CoreArithmeticNs2332 := mul_nonneg hnn h_log_abs_le_hyp_18
      linarith
    linarith

end Arithmetic2.Roth.Subspace2
