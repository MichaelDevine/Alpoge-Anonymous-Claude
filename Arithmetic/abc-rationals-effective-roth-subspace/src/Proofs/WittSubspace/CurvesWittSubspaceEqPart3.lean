import Proofs.WittSubspace.CurvesWittSubspaceEqPart2
import Proofs.WittSubspace.CurvesWeightWeightedHomogIff
import Proofs.CoreArithmetic.CurvesMvpolyPolyEq

noncomputable section

namespace ExplicitBounds.Curves

open NumberField Polynomial Module PlacedTensorLiouville Arithmetic2 Arithmetic2.D PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem witt_subspace_eq_lem_776 {a N : ℕ} (hN : 1 ≤ N) :
    a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

private theorem witt_subspace_eq_lem_2826 {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤
    polynomialRingsDef_322 p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (polynomialRingsDef_322 p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + polynomialRingsDef_322 p a N := by
  zify [hN, hD]
  simp only [polynomialRingsDef_322]
  push_cast
  ring

private theorem witt_subspace_eq_lem_2004 {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N)
    (hD : (a + 1) * p ≤ polynomialRingsDef_322 p a N) (h2 : 2 * p ≤ p * (a * N * (N - 1)) +
        polynomialRingsDef_322 p a N) :
    p * (a * (N - 1) * (N - 1)) + (polynomialRingsDef_322 p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + polynomialRingsDef_322 p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [polynomialRingsDef_322]
  push_cast
  ring

theorem witt_subspace_eq_lem_3246 : Curves.IsWittMvpolyPolyLtPred24 := by
  intro p _ K _ _ _ a N IsNormExistsPred56 C0 b hL _ hA q qs core_arithmetic_eq_lem_856 R R' h_step_hyp_11990 h_step_hyp_57186 hq hqs hqt
  obtain ⟨α, β, lam, h_ne_zero_hyp_1494⟩ := hL.prop_fld_1484
  have sumDef_264 := h_ne_zero_hyp_1494.val_fld_6656
  obtain ⟨polynomial_rings_lt_lem_106, hN2, hmonic, IsPolyCoeffNatDegLePred6, hwG, -, -, h_step_hyp_27642, hwb, h_step_hyp_6976, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, matrix_linear_le_lem_250, hmono, hdt, diff_deriv_eq_lem_12, log_height_le_lem_26, h_le_hyp_8244, -⟩ := Curves.core_arithmetic_eq_lem_22398 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have h_le_hyp_9190 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_le_hyp_1958 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have val_fld_1424 : (a + 1) * p ≤ polynomialRingsDef_322 p a N :=
      by simp only [polynomialRingsDef_322]; nlinarith
  have h_eq_hyp_2802 : 2 * p ≤ polynomialRingsDef_322 p a N := by simp only [polynomialRingsDef_322]; nlinarith
  have h_step_hyp_44218 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have val_fld_2760 := witt_subspace_eq_lem_2826 hN1 val_fld_1424
  have h_le_hyp_816 : 2 * p ≤ p * (a * N * (N - 1)) + polynomialRingsDef_322 p a N := by omega
  have val_fld_6084 := witt_subspace_eq_lem_2004 hN1 h_le_hyp_9190 val_fld_1424 h_le_hyp_816
  have val_fld_4034 := witt_subspace_eq_lem_776 (a := a) hN1
  simp only [absDef_336]
  unfold IsPolynomialRingsEqPred902 at h_step_hyp_57186
  generalize h_le_hyp_1668 : IsNormExistsPred56.map (MvPolynomial.map (wittPrimeDef_8 (p := p) (K := K))) = IsPrimeAbsMemPred at *
  generalize hG : Curves.mvpolyPolyDef_462 IsPrimeAbsMemPred = G at *
  generalize hc : mvpolyPolyMvpolyDef_50 C0 = c at *
  generalize hΔ : mvpolyPolyDef_348 (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred)) = Δ at *
  generalize hD : polynomialRingsDef_322 p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize h_step_hyp_48370 : a * (N - 1) * (N - 1) = artin_galois_le_lem_2990 at *
  generalize hk : polynomialRingsDef_1078 p N = k at *
  have h_le_hyp_1128 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans h_step_hyp_44218 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have h_step_hyp_44512 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a m u :=
      fun h hu => h ▸ hu
  have polynomial_rings_le_lem_1686 : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a m u :=
    fun h hu => hmono _ _ _ h hu
  have h_step_hyp_59422 : ∀ {n m : ℕ} {u v : K[X][X]}, CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a m v →
      CombinatoricsGraphNs552 a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu core_arithmetic_eq_lem_15176 => h_step_hyp_44512 (by push_cast; ring) (hmul _ _ _ _ hu core_arithmetic_eq_lem_15176)
  have h_step_hyp_21250 : ∀ {n : ℕ} {u v : K[X][X]}, CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a n v → CombinatoricsGraphNs552 a n (u - v) :=
    fun hu core_arithmetic_eq_lem_15176 => (matrix_linear_le_lem_250 _ _ _ hu core_arithmetic_eq_lem_15176).2
  have h_step_hyp_61686 : CombinatoricsGraphNs552 a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have h_step_hyp_40192 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a ((m * n : ℕ) : ℤ) (u ^
      m) := by
    intro n u m hu
    induction m with
    | zero => simpa using h_step_hyp_61686
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact h_step_hyp_59422 ih hu
  have h_step_hyp_13044 : CombinatoricsGraphNs552 a ((D - (a + 1) * p : ℕ) : ℤ) qs :=
    h_step_hyp_44512 (by push_cast [Nat.cast_sub val_fld_1424]; ring) hqs
  have h_step_hyp_56210 : CombinatoricsGraphNs552 a ((D - 2 * p : ℕ) : ℤ) core_arithmetic_eq_lem_856 := h_step_hyp_44512
      (by push_cast [Nat.cast_sub h_eq_hyp_2802]; ring) hqt
  have h_le_hyp_5800 : CombinatoricsGraphNs552 a (artin_galois_le_lem_2990 : ℕ) b := h_step_hyp_44512 (by rw [← h_step_hyp_48370]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have h_le_hyp_2026 : CombinatoricsGraphNs552 a ((p * (a * N) : ℕ) : ℤ) c := h_step_hyp_44512 (by push_cast; ring) hwc
  have h_log_le_hyp_542 : CombinatoricsGraphNs552 a ((a * N : ℕ) : ℤ) G := h_step_hyp_44512 (by push_cast; ring) hwG
  have h_le_hyp_7400 : CombinatoricsGraphNs552 a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    h_step_hyp_44512 (by push_cast [Nat.cast_sub h_le_hyp_1958]; ring) (diff_deriv_eq_lem_12 _ _ h_log_le_hyp_542)
  have h_step_hyp_27866 : CombinatoricsGraphNs552 a ((a * N - 1 : ℕ) : ℤ) (derivDef_132 G) :=
    h_step_hyp_44512 (by push_cast [Nat.cast_sub h_le_hyp_9190]; ring) (hdt _ _ h_log_le_hyp_542)
  have h_step_hyp_486 : Δ ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at h_step_hyp_27642
    omega
  have h_step_hyp_46558 : CombinatoricsGraphNs552 a (δ : ℕ) (C Δ) := by
    have h' := (h_le_hyp_8244 ((0 : ℕ) : ℤ) Δ 1 h_step_hyp_486).2 h_step_hyp_61686
    rw [mul_one, h_step_hyp_27642] at h'
    exact h_step_hyp_44512 (by simp) h'
  have h_mem_hyp_1210 : CombinatoricsGraphNs552 a ((p * δ + D : ℕ) : ℤ) R := by
    refine polynomial_rings_le_lem_1686 ?_ h_step_hyp_57186.1
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  have h_step_hyp_53408 : CombinatoricsGraphNs552 a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine polynomial_rings_le_lem_1686 ?_ h_step_hyp_57186.2
    push_cast [Nat.cast_sub h_le_hyp_816]
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  obtain ⟨hb1, h_step_hyp_3680⟩ := h_step_hyp_6976
  have h_step_hyp_59098 : CombinatoricsGraphNs552 a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : CombinatoricsGraphNs552 a (δ : ℕ) (C Δ - b * derivative G) :=
      h_step_hyp_21250 h_step_hyp_46558 (h_step_hyp_44512 (by rw [val_fld_4034]) (h_step_hyp_59422 h_le_hyp_5800 h_le_hyp_7400))
    have h' := (log_height_le_lem_26 N _ G _ hmonic IsPolyCoeffNatDegLePred6 hwG hnum).2
    rw [h_step_hyp_3680, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_hyp_44512 (by push_cast [Nat.cast_sub h_step_hyp_44218]; ring) h'
  obtain ⟨h1, h_step_hyp_26740⟩ := h_step_hyp_11990.1
  have h_step_hyp_8280 : CombinatoricsGraphNs552 a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : CombinatoricsGraphNs552 a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact h_step_hyp_59422 (h_step_hyp_40192 p h_step_hyp_46558) hq
    have t2 : CombinatoricsGraphNs552 a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      polynomial_rings_le_lem_1686 (by rw [← val_fld_2760]; push_cast; linarith) (h_step_hyp_59422 (h_step_hyp_59422 (h_step_hyp_40192 p h_le_hyp_5800) h_le_hyp_2026) h_step_hyp_13044)
    have h' := (log_height_le_lem_26 N _ G _ hmonic IsPolyCoeffNatDegLePred6 hwG (h_step_hyp_21250 (h_step_hyp_21250 t1 t2) h_mem_hyp_1210)).2
    rw [h_step_hyp_26740, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_hyp_44512 (by push_cast [Nat.cast_sub (le_trans h_le_hyp_1128 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, h_log_height_hyp⟩ := h_step_hyp_11990.2
  have h_eq_hyp_4844 : CombinatoricsGraphNs552 a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : CombinatoricsGraphNs552 a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * core_arithmetic_eq_lem_856) := by
      rw [C_pow]
      exact h_step_hyp_44512 (by congr 1; omega) (h_step_hyp_59422 (h_step_hyp_40192 p h_step_hyp_46558) h_step_hyp_56210)
    have t2 : CombinatoricsGraphNs552 a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * derivDef_132 G ^ p * qs) :=
      h_step_hyp_44512 (by rw [← val_fld_6084]; push_cast; ring) (h_step_hyp_59422 (h_step_hyp_59422 (h_step_hyp_40192 p h_le_hyp_5800) (h_step_hyp_40192 p h_step_hyp_27866)) h_step_hyp_13044)
    have h' := (log_height_le_lem_26 N _ G _ hmonic IsPolyCoeffNatDegLePred6 hwG (h_step_hyp_21250 (h_step_hyp_21250 t1 t2) h_step_hyp_53408)).2
    rw [h_log_height_hyp, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_hyp_44512 (by push_cast [Nat.cast_sub h_le_hyp_1128]; ring) h'
  have hCF : WittSubspaceNs396 a (a * N) IsPrimeAbsMemPred := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [sumDef_264.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact sumDef_264.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [sumDef_264.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have h_eq_hyp_3324 := hCF.mvpoly_poly_deriv_mem_lem
  have h_deriv_eq_hyp_20 : (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred)).IsHomogeneous δ := by
    have h' := witt_subspace_prop_of_coeff_lem_10 sumDef_264 h_eq_hyp_3324.1 h_eq_hyp_3324.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [h_le_hyp_1958, hN1]; ring] at h'
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 IsPrimeAbsMemPred)) =
        ξ (0, 0) ^ (a * N) * polynomialRingsDef_830 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (IsWittSubspaceLtPred K (MvPolynomial.pderiv 1 (mvpolyPolyMvpolyDef_146 IsPrimeAbsMemPred))) =
        ξ (0, 0) ^ (a * N - a) *
          polynomialRingsDef_830 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (IsWittSubspaceLtPred K (MvPolynomial.pderiv 2 (mvpolyPolyMvpolyDef_146 IsPrimeAbsMemPred))) =
        ξ (0, 0) ^ (a * N - 1) * polynomialRingsDef_830 (derivDef_132 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)
            ∧
      MvPolynomial.eval ξ (IsWittSubspaceLtPred K C0) =
        ξ (0, 0) ^ (p * (a * N)) * polynomialRingsDef_830 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (IsWittSubspaceLtPred K (MvPolynomial.rename ![(0 : Fin 3), 2] (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative
          IsPrimeAbsMemPred)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mvpoly_poly_eq_lem_1402 hCF ξ hx, hG]
    · rw [mvpoly_poly_deriv_eq_lem_198, mvpoly_poly_eq_lem_1402 h_eq_hyp_3324 ξ hx, mvpoly_poly_weighted_homog_eq_lem_24, hG]
    · rw [mvpoly_poly_deriv_eq_lem_176, mvpoly_poly_eq_lem_1402 hCF.witt_subspace_prop_lem_834 ξ hx, poly_deriv_coeff_eq_lem_4, hG]
    · rw [mvpoly_poly_eq_lem_1738 hL.weighted_homog_eq_lem_32 ξ hx, hc]
    · rw [mvpoly_poly_eq_lem_1892 h_deriv_eq_hyp_20 ξ hx, hΔ]
  have val_fld_3716 := hL.val_fld_1032
  rw [mvpoly_poly_eq_lem_2566, h_le_hyp_1668] at val_fld_3716
  have h_mvpoly_poly_hyp_76 := mvpoly_poly_deriv_eq_lem_132 C0 (weighted_homog_prop_lem hCF)
  rw [← val_fld_3716] at h_mvpoly_poly_hyp_76
  set CoreArithmeticNs1616 := (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_50 p K)
      (mvpolyPolyMvpolyDef_146 IsNormExistsPred56)).coeff 1
  set h_matrix_det_eq_hyp_8 := IsWittSubspaceLtPred K (MvPolynomial.rename ![(0 : Fin 3), 2] (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred)))
  set CoreArithmeticNs2152 := IsWittSubspaceLtPred K (mvpolyPolyMvpolyDef_146 IsPrimeAbsMemPred)
  set coreArithmeticDef_664 := IsWittSubspaceLtPred K (MvPolynomial.pderiv 1 (mvpolyPolyMvpolyDef_146 IsPrimeAbsMemPred))
  set complex_analytic_eq_lem_662 := IsWittSubspaceLtPred K (MvPolynomial.pderiv 2 (mvpolyPolyMvpolyDef_146 IsPrimeAbsMemPred))
  set x0 : wittMvpolyDef_18 K := MvPolynomial.X ((0 : Fin 3), (0 : Fin 2))
  have h_zmod_eq_hyp_14 : h_matrix_det_eq_hyp_8 - mvpolyPolySumDef_48 a artin_galois_le_lem_2990 b * coreArithmeticDef_664 = CoreArithmeticNs2152 * mvpolyPolySumDef_48 a (δ - a * N) hb1 := by
    refine witt_subspace_eq_of_mvpoly_poly_lem_198 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, mvpolyPolyMvpolyDef_202, -, -, h_eq_hyp_5196⟩ := ev ξ hx
    have h_step_hyp_45892 := congrArg (fun u => polynomialRingsDef_830 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_step_hyp_3680
    simp only [polynomial_rings_eq_of_norm_lem_16, polynomial_rings_eq_of_mvpoly_poly_lem_234, poly_eq_of_mvpoly_lem_74] at h_step_hyp_45892
    rw [map_sub, map_mul, map_mul, h_eq_hyp_5196, mvpolyPolyMvpolyDef_202, e0, mvpoly_poly_eq_lem_156 h_le_hyp_5800 ξ hx, mvpoly_poly_eq_lem_156 h_step_hyp_59098 ξ hx]
    set x := ξ (0, 0)
    have linear_recurrence_eq_lem_486 : x ^ artin_galois_le_lem_2990 * x ^ (a * N - a) = x ^ δ := by rw [← pow_add, val_fld_4034]
    have linear_recurrence_eq_lem_500 : x ^ (a * N) * x ^ (δ - a * N) = x ^ δ := by rw [← pow_add, Nat.add_sub_cancel' h_step_hyp_44218]
    linear_combination x ^ δ * h_step_hyp_45892 - (polynomialRingsDef_830 b _ _ * polynomialRingsDef_830 (derivative G) _ _) * linear_recurrence_eq_lem_486 -
      (polynomialRingsDef_830 G _ _ * polynomialRingsDef_830 hb1 _ _) * linear_recurrence_eq_lem_500
  have hB1 : h_matrix_det_eq_hyp_8 ^ p * mvpolyPolySumDef_48 a D q - x0 ^ p * mvpolyPolySumDef_48 a artin_galois_le_lem_2990 b ^ p * mvpolyPolySumDef_48 a (D - (a
      + 1) * p) qs *
      IsWittSubspaceLtPred K C0 - mvpolyPolySumDef_48 a (p * δ + D) R = CoreArithmeticNs2152 * mvpolyPolySumDef_48 a (p * δ + D - a * N) h1 :=
          by
    refine witt_subspace_eq_of_mvpoly_poly_lem_198 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, -, polynomialRingsDef_244, h_eq_hyp_5196⟩ := ev ξ hx
    have h_step_hyp_45892 := congrArg (fun u => polynomialRingsDef_830 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_step_hyp_26740
    simp only [polynomial_rings_eq_of_norm_lem_16, polynomial_rings_eq_of_mvpoly_poly_lem_234, polynomial_rings_eq_of_norm_lem_2, poly_eq_of_mvpoly_lem_74, Polynomial.eval_pow] at h_step_hyp_45892
    simp only [x0, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [h_eq_hyp_5196, e0, polynomialRingsDef_244, mvpoly_poly_eq_lem_156 hq ξ hx, mvpoly_poly_eq_lem_156 h_le_hyp_5800 ξ hx, mvpoly_poly_eq_lem_156 h_step_hyp_13044 ξ hx,
      mvpoly_poly_eq_lem_156 h_mem_hyp_1210 ξ hx, mvpoly_poly_eq_lem_156 h_step_hyp_8280 ξ hx]
    set x := ξ (0, 0)
    have linear_recurrence_eq_lem_486 : (x ^ δ) ^ p * x ^ D = x ^ (p * δ + D) := by rw [← pow_mul, ← pow_add, mul_comm δ p]
    have linear_recurrence_eq_lem_500 : x ^ p * (x ^ artin_galois_le_lem_2990) ^ p * x ^ (D - (a + 1) * p) * x ^ (p * (a * N)) =
        x ^ (p * δ + D) := by
      rw [← val_fld_2760]
      ring
    have linear_recurrence_eq_lem_320 : x ^ (a * N) * x ^ (p * δ + D - a * N) = x ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D) * h_step_hyp_45892 + (Δ.eval _ ^ p * polynomialRingsDef_830 q _ _) * linear_recurrence_eq_lem_486 -
      (polynomialRingsDef_830 b _ _ ^ p * polynomialRingsDef_830 qs _ _ * polynomialRingsDef_830 c _ _) * linear_recurrence_eq_lem_500 - (polynomialRingsDef_830 G _ _ * polynomialRingsDef_830 h1 _ _) *
          linear_recurrence_eq_lem_320
  have val_fld_2436 : h_matrix_det_eq_hyp_8 ^ p * mvpolyPolySumDef_48 a (D - 2 * p) core_arithmetic_eq_lem_856 - mvpolyPolySumDef_48 a artin_galois_le_lem_2990 b ^ p * mvpolyPolySumDef_48 a (D -
      (a + 1) * p) qs *
      complex_analytic_eq_lem_662 ^ p - mvpolyPolySumDef_48 a (p * δ + D - 2 * p) R' = CoreArithmeticNs2152 * mvpolyPolySumDef_48 a (p * δ + D - 2 * p - a *
          N) h2 := by
    refine witt_subspace_eq_of_mvpoly_poly_lem_198 ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, complexAnalyticDef_58, -, h_eq_hyp_5196⟩ := ev ξ hx
    have h_step_hyp_45892 := congrArg (fun u => polynomialRingsDef_830 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_log_height_hyp
    simp only [polynomial_rings_eq_of_norm_lem_16, polynomial_rings_eq_of_mvpoly_poly_lem_234, polynomial_rings_eq_of_norm_lem_2, poly_eq_of_mvpoly_lem_74, Polynomial.eval_pow] at h_step_hyp_45892
    simp only [map_sub, map_mul, map_pow]
    rw [h_eq_hyp_5196, e0, complexAnalyticDef_58, mvpoly_poly_eq_lem_156 h_step_hyp_56210 ξ hx, mvpoly_poly_eq_lem_156 h_le_hyp_5800 ξ hx, mvpoly_poly_eq_lem_156 h_step_hyp_13044 ξ hx,
      mvpoly_poly_eq_lem_156 h_step_hyp_53408 ξ hx, mvpoly_poly_eq_lem_156 h_eq_hyp_4844 ξ hx]
    set x := ξ (0, 0)
    have linear_recurrence_eq_lem_486 : (x ^ δ) ^ p * x ^ (D - 2 * p) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have linear_recurrence_eq_lem_500 : (x ^ artin_galois_le_lem_2990) ^ p * x ^ (D - (a + 1) * p) * (x ^ (a * N - 1)) ^ p =
        x ^ (p * δ + D - 2 * p) := by
      rw [← val_fld_6084]
      ring
    have linear_recurrence_eq_lem_320 : x ^ (a * N) * x ^ (p * δ + D - 2 * p - a * N) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D - 2 * p) * h_step_hyp_45892 + (Δ.eval _ ^ p * polynomialRingsDef_830 core_arithmetic_eq_lem_856 _ _) * linear_recurrence_eq_lem_486 -
      (polynomialRingsDef_830 b _ _ ^ p * polynomialRingsDef_830 qs _ _ * polynomialRingsDef_830 (derivDef_132 G) _ _ ^ p) * linear_recurrence_eq_lem_500 - (polynomialRingsDef_830 G _ _ *
          polynomialRingsDef_830 h2 _ _) * linear_recurrence_eq_lem_320
  have h_step_hyp_35898 : h_matrix_det_eq_hyp_8 ^ p = mvpolyPolySumDef_48 a artin_galois_le_lem_2990 b ^ p * coreArithmeticDef_664 ^ p + CoreArithmeticNs2152 ^ p * mvpolyPolySumDef_48 a (δ - a * N) hb1 ^
      p := by
    rw [show h_matrix_det_eq_hyp_8 = mvpolyPolySumDef_48 a artin_galois_le_lem_2990 b * coreArithmeticDef_664 + CoreArithmeticNs2152 * mvpolyPolySumDef_48 a (δ - a * N) hb1
        by linear_combination h_zmod_eq_hyp_14,
      add_pow_char, mul_pow, mul_pow]
  have key : h_matrix_det_eq_hyp_8 ^ p * (mvpolyPolySumDef_48 a D q + mvpolyPolySumDef_48 a (D - (a + 1) * p) qs * mvpolyPolyDef_1082 p a +
        mvpolyPolySumDef_48 a (D - 2 * p) core_arithmetic_eq_lem_856 * mvpolyPolyDef_1328 p) =
      mvpolyPolySumDef_48 a (p * δ + D) R + mvpolyPolySumDef_48 a (p * δ + D - 2 * p) R' * mvpolyPolyDef_1328 p +
        CoreArithmeticNs2152 * (mvpolyPolySumDef_48 a (p * δ + D - a * N) h1 + mvpolyPolySumDef_48 a (p * δ + D - 2 * p - a * N) h2
            * mvpolyPolyDef_1328 p) +
        CoreArithmeticNs2152 ^ p * (mvpolyPolySumDef_48 a (δ - a * N) hb1 ^ p * mvpolyPolySumDef_48 a (D - (a + 1) * p) qs *
            mvpolyPolyDef_1082 p a -
          ((a * N : ℕ) : wittMvpolyDef_18 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) *
            mvpolyPolySumDef_48 a artin_galois_le_lem_2990 b ^ p * mvpolyPolySumDef_48 a (D - (a + 1) * p) qs) +
        CoreArithmeticNs1616 * (x0 ^ p * mvpolyPolySumDef_48 a artin_galois_le_lem_2990 b ^ p * mvpolyPolySumDef_48 a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + mvpolyPolyDef_1328 p * val_fld_2436 + (mvpolyPolySumDef_48 a (D - (a + 1) * p) qs * mvpolyPolyDef_1082 p
        a) * h_step_hyp_35898 -
      (mvpolyPolySumDef_48 a artin_galois_le_lem_2990 b ^ p * mvpolyPolySumDef_48 a (D - (a + 1) * p) qs) * h_mvpoly_poly_hyp_76
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : wittMvpolyDef_18 K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (mvpolyPolyDef_1180 a
        p) m →
        φ.IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : wittMvpolyDef_18 K) ^ n).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) (n *
            mvpolyPolyDef_1180 a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (mvpolyPolyDef_1180 a p) v).pow n
    have hX1 : ∀ v : Fin 3 × Fin 2,
        (MvPolynomial.X v : wittMvpolyDef_18 K).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p)
            (mvpolyPolyDef_1180 a p v) :=
      MvPolynomial.isWeightedHomogeneous_X K (mvpolyPolyDef_1180 a p)
    have h_mem_hyp_3354 : (MvPolynomial.C (a : K) : wittMvpolyDef_18 K) = (a : wittMvpolyDef_18 K) := map_natCast _ _
    have hS1 : (mvpolyPolyDef_1082 p a : wittMvpolyDef_18 K).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) (p + p *
        a) := by
      rw [mvpolyPolyDef_1082, ← h_mem_hyp_3354]
      exact (wt (by simp [mvpolyPolyDef_1180, wittSubspaceDef_870]) ((hX (0, 0) p).mul (hX1 (1, 1)))).sub
        (wt (by simp [mvpolyPolyDef_1180, wittSubspaceDef_870]; ring)
          (((MvPolynomial.isWeightedHomogeneous_C (mvpolyPolyDef_1180 a p) (a : K)).mul
            (hX (1, 0) p)).mul (hX1 (0, 1))))
    have val_fld_5822 : (mvpolyPolyDef_1328 p : wittMvpolyDef_18 K).IsWeightedHomogeneous (mvpolyPolyDef_1180 a p) (2 * p) :=
        by
      rw [mvpolyPolyDef_1328]
      exact (wt
          (by simp [mvpolyPolyDef_1180, wittSubspaceDef_870]; ring) ((hX (0, 0) p).mul (hX1 (2, 1)))).sub
        (wt (by simp [mvpolyPolyDef_1180, wittSubspaceDef_870]; ring) ((hX (2, 0) p).mul (hX1 (0, 1))))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((weighted_homog_prop_lem_34 p h_step_hyp_13044).mul hS1)
    have matrix_linear_eq_lem_9940 := wt (n := D) (by omega) ((weighted_homog_prop_lem_34 p h_step_hyp_56210).mul val_fld_5822)
    exact ((weighted_homog_prop_lem_34 p hq).add e2).add matrix_linear_eq_lem_9940
  ·
    obtain ⟨A1, hA1⟩ := mvpoly_poly_dvd_lem_14 h_step_hyp_57186.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := mvpoly_poly_dvd_lem_14 h_step_hyp_57186.2 (D + k) (e := p * δ + D - 2 * p)
      (by push_cast [Nat.cast_sub h_le_hyp_816]; linarith)
    rw [key, hA1, hA2]
    have m0 : x0 ^ (D + k) ∈ Ideal.span {x0 ^ (D + k), CoreArithmeticNs2152, CoreArithmeticNs1616} := Ideal.subset_span (by simp)
    have h_step_hyp_24048 : CoreArithmeticNs2152 ∈ Ideal.span {x0 ^ (D + k), CoreArithmeticNs2152, CoreArithmeticNs1616} := Ideal.subset_span (by simp)
    have h_witt_mvpoly_hyp : CoreArithmeticNs1616 ∈ Ideal.span {x0 ^ (D + k), CoreArithmeticNs2152, CoreArithmeticNs1616} := Ideal.subset_span (by simp)
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_step_hyp_24048))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_step_hyp_24048 p hp1))) (Ideal.mul_mem_right _ _ h_witt_mvpoly_hyp)
  ·
    intro ξ h_step_hyp_17072 h_step_hyp_34906 hx _ h_eq_hyp_1778 hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, h_step_hyp_17072, h_step_hyp_34906, mul_zero, zero_mul, add_zero,
      zero_pow (Nat.pos_iff_ne_zero.mp hp1)] at hk'
    rw [mvpoly_poly_eq_lem_156 h_mem_hyp_1210 ξ hx, mvpoly_poly_eq_lem_156 h_step_hyp_53408 ξ hx] at hk'
    apply h_eq_hyp_1778
    set x := ξ (0, 0)
    set t0 := ξ (2, 0) / x
    set s0 := ξ (1, 0) / x ^ a
    have linear_recurrence_eq_lem_844 : x ^ (p * δ + D) = x ^ (p * δ + D - 2 * p) * x ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [linear_recurrence_eq_lem_844] at hk'
    have h5 : x ^ (p * δ + D - 2 * p) *
        (x ^ (2 * p) * polynomialRingsDef_830 R t0 s0 + polynomialRingsDef_830 R' t0 s0 * MvPolynomial.eval ξ (mvpolyPolyDef_1328 p)) =
            0 := by
      linear_combination -hk'
    have core_arithmetic_eq_lem_23628 := (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hx)
    field_simp
    linear_combination core_arithmetic_eq_lem_23628

end ExplicitBounds.Curves
