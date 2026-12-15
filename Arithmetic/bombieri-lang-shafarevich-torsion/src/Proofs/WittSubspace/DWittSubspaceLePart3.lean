import Proofs.WittSubspace.DWittSubspaceEq

noncomputable section
namespace Arithmetic2.D
open Polynomial

theorem witt_subspace_le_lem_698 {a N : ℕ} (hN : 1 ≤ N) : a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

theorem witt_subspace_eq_lem_2650 {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤ PolynomialRingsNs1498 p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (PolynomialRingsNs1498 p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + PolynomialRingsNs1498 p a N := by
  zify [hN, hD]
  simp only [PolynomialRingsNs1498]
  push_cast
  ring

theorem witt_subspace_eq_lem_2010 {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N) (hD : (a + 1) * p ≤ PolynomialRingsNs1498 p a N)
    (h2 : 2 * p ≤ p * (a * N * (N - 1)) + PolynomialRingsNs1498 p a N) :
    p * (a * (N - 1) * (N - 1)) + (PolynomialRingsNs1498 p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + PolynomialRingsNs1498 p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [PolynomialRingsNs1498]
  push_cast
  ring

theorem witt_subspace_prop_of_coeff_lem (h0 : WittSubspaceStruct126)
    (hres : ∀ {F : Type} [Field F] {a N w : ℕ} {G H : (ArtinGaloisNs1316 F)[X]}, PolynomialRingsNs232 a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (tensor_liouville_le_lem_2 G H).IsHomogeneous (N * w)) : IsWittMvpolyPolyLtPred24 := by
  intro p _ K _ _ _ a N IsNormExistsPred56 C0 b hL _ hA q qs core_arithmetic_eq_lem_856 R R' h_step_hyp_11990 h_step_hyp_57186 hq hqs hqt
  obtain ⟨α, β, lam, h_ne_zero_hyp_1494⟩ := hL.data
  have sumDef_264 := h_ne_zero_hyp_1494.form
  have h_eq_hyp_7590 := hL.hom
  have hw1 := hL.abelianHeightsDef_260
  obtain ⟨polynomial_rings_lt_lem_106, hN2, hmonic, IsPolyCoeffNatDegLePred6, hwG, -, -, h_step_hyp_27642, hwb, h_step_hyp_6976, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, matrix_linear_le_lem_250, hmono, hdt, diff_deriv_eq_lem_12, log_height_le_lem_26, h_le_hyp_8244, -⟩ := h0 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have h_le_hyp_9190 : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h_le_hyp_1958 : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have val_fld_1424 : (a + 1) * p ≤ PolynomialRingsNs1498 p a N := by
    simp only [PolynomialRingsNs1498]
    nlinarith
  have h_eq_hyp_2802 : 2 * p ≤ PolynomialRingsNs1498 p a N := by
    simp only [PolynomialRingsNs1498]
    nlinarith
  have h_step_hyp_44218 : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have val_fld_2760 := witt_subspace_eq_lem_2650 hN1 val_fld_1424
  have h_le_hyp_816 : 2 * p ≤ p * (a * N * (N - 1)) + PolynomialRingsNs1498 p a N := by omega
  have val_fld_6084 := witt_subspace_eq_lem_2010 hN1 h_le_hyp_9190 val_fld_1424 h_le_hyp_816
  have val_fld_4034 := witt_subspace_le_lem_698 (a := a) hN1
  simp only [ComplexAnalyticNs62]
  unfold CoreArithmeticNs3798 at h_step_hyp_57186
  generalize h_le_hyp_1668 : IsNormExistsPred56.map (MvPolynomial.map (wittPrimeDef_28 (p := p) (K := K))) = IsPrimeAbsMemPred at *
  generalize hG : mvpolyPolyCoeffDef_20 IsPrimeAbsMemPred = G at *
  generalize hc : mvpolyPolyMvpolyDef_374 C0 = c at *
  generalize hΔ : mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred)) = Δ at *
  generalize hD : PolynomialRingsNs1498 p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize h_step_hyp_48370 : a * (N - 1) * (N - 1) = artin_galois_le_lem_2990 at *
  generalize hk : linear_recurrence_eq_lem_486 p N = k at *
  have h_le_hyp_1128 : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans h_step_hyp_44218 (Nat.le_mul_of_pos_left δ hp1)
    omega
  have h_step_hyp_44512 : ∀ {n m : ℤ} {u : K[X][X]}, n = m → ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a m u := fun h hu => h ▸ hu
  have polynomial_rings_le_lem_1686 : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a m u := fun h hu => hmono _ _ _ h hu
  have h_step_hyp_59422 : ∀ {n m : ℕ} {u v : K[X][X]}, ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a m v → ConvexMeasureNs1494 a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu core_arithmetic_eq_lem_15176 => h_step_hyp_44512 (by push_cast; ring) (hmul _ _ _ _ hu core_arithmetic_eq_lem_15176)
  have h_step_hyp_21250 : ∀ {n : ℕ} {u v : K[X][X]}, ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a n v → ConvexMeasureNs1494 a n (u - v) :=
    fun hu core_arithmetic_eq_lem_15176 => (matrix_linear_le_lem_250 _ _ _ hu core_arithmetic_eq_lem_15176).2
  have h_step_hyp_61686 : ConvexMeasureNs1494 a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have h_step_hyp_40192 : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a ((m * n : ℕ) : ℤ) (u ^ m) := by
    intro n u m hu
    induction m with
    | zero => simpa using h_step_hyp_61686
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact h_step_hyp_59422 ih hu
  have h_step_hyp_13044 : ConvexMeasureNs1494 a ((D - (a + 1) * p : ℕ) : ℤ) qs := h_step_hyp_44512 (by push_cast [Nat.cast_sub val_fld_1424]; ring) hqs
  have h_step_hyp_56210 : ConvexMeasureNs1494 a ((D - 2 * p : ℕ) : ℤ) core_arithmetic_eq_lem_856 := h_step_hyp_44512 (by push_cast [Nat.cast_sub h_eq_hyp_2802]; ring) hqt
  have h_le_hyp_5800 : ConvexMeasureNs1494 a (artin_galois_le_lem_2990 : ℕ) b := h_step_hyp_44512 (by rw [← h_step_hyp_48370]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have h_le_hyp_2026 : ConvexMeasureNs1494 a ((p * (a * N) : ℕ) : ℤ) c := h_step_hyp_44512 (by push_cast; ring) hwc
  have h_log_le_hyp_542 : ConvexMeasureNs1494 a ((a * N : ℕ) : ℤ) G := h_step_hyp_44512 (by push_cast; ring) hwG
  have h_le_hyp_7400 : ConvexMeasureNs1494 a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    h_step_hyp_44512 (by push_cast [Nat.cast_sub h_le_hyp_1958]; ring) (diff_deriv_eq_lem_12 _ _ h_log_le_hyp_542)
  have h_step_hyp_27866 : ConvexMeasureNs1494 a ((a * N - 1 : ℕ) : ℤ) (matrix_det_sum_eq_lem G) :=
    h_step_hyp_44512 (by push_cast [Nat.cast_sub h_le_hyp_9190]; ring) (hdt _ _ h_log_le_hyp_542)
  have h_step_hyp_486 : Δ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at h_step_hyp_27642
    omega
  have h_step_hyp_46558 : ConvexMeasureNs1494 a (δ : ℕ) (C Δ) := by
    have h' := (h_le_hyp_8244 ((0 : ℕ) : ℤ) Δ 1 h_step_hyp_486).2 h_step_hyp_61686
    rw [mul_one, h_step_hyp_27642] at h'
    exact h_step_hyp_44512 (by simp) h'
  have core_arithmetic_exists_lem_758 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hD0 : (0 : ℤ) ≤ D := Nat.cast_nonneg D
  have h_mem_hyp_1210 : ConvexMeasureNs1494 a ((p * δ + D : ℕ) : ℤ) R := by
    refine polynomial_rings_le_lem_1686 ?_ h_step_hyp_57186.1
    push_cast
    linarith
  have h_step_hyp_53408 : ConvexMeasureNs1494 a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine polynomial_rings_le_lem_1686 ?_ h_step_hyp_57186.2
    push_cast [Nat.cast_sub h_le_hyp_816]
    linarith
  obtain ⟨hb1, h_step_hyp_3680⟩ := h_step_hyp_6976
  have h_step_hyp_59098 : ConvexMeasureNs1494 a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : ConvexMeasureNs1494 a (δ : ℕ) (C Δ - b * derivative G) := h_step_hyp_21250 h_step_hyp_46558 (h_step_hyp_44512 (by rw [val_fld_4034]) (h_step_hyp_59422 h_le_hyp_5800 h_le_hyp_7400))
    have h' := (log_height_le_lem_26 N _ G _ hmonic IsPolyCoeffNatDegLePred6 hwG hnum).2
    rw [h_step_hyp_3680, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_hyp_44512 (by push_cast [Nat.cast_sub h_step_hyp_44218]; ring) h'
  obtain ⟨h1, h_step_hyp_26740⟩ := h_step_hyp_11990.1
  have h_step_hyp_8280 : ConvexMeasureNs1494 a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : ConvexMeasureNs1494 a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact h_step_hyp_59422 (h_step_hyp_40192 p h_step_hyp_46558) hq
    have t2 : ConvexMeasureNs1494 a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      polynomial_rings_le_lem_1686 (by rw [← val_fld_2760]; push_cast; linarith) (h_step_hyp_59422 (h_step_hyp_59422 (h_step_hyp_40192 p h_le_hyp_5800) h_le_hyp_2026) h_step_hyp_13044)
    have h' := (log_height_le_lem_26 N _ G _ hmonic IsPolyCoeffNatDegLePred6 hwG (h_step_hyp_21250 (h_step_hyp_21250 t1 t2) h_mem_hyp_1210)).2
    rw [h_step_hyp_26740, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_hyp_44512 (by push_cast [Nat.cast_sub (le_trans h_le_hyp_1128 (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, h_log_height_hyp⟩ := h_step_hyp_11990.2
  have h_eq_hyp_4844 : ConvexMeasureNs1494 a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : ConvexMeasureNs1494 a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * core_arithmetic_eq_lem_856) := by
      rw [C_pow]
      exact h_step_hyp_44512 (by congr 1; omega) (h_step_hyp_59422 (h_step_hyp_40192 p h_step_hyp_46558) h_step_hyp_56210)
    have t2 : ConvexMeasureNs1494 a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * matrix_det_sum_eq_lem G ^ p * qs) :=
      h_step_hyp_44512 (by rw [← val_fld_6084]; push_cast; ring) (h_step_hyp_59422 (h_step_hyp_59422 (h_step_hyp_40192 p h_le_hyp_5800) (h_step_hyp_40192 p h_step_hyp_27866)) h_step_hyp_13044)
    have h' := (log_height_le_lem_26 N _ G _ hmonic IsPolyCoeffNatDegLePred6 hwG (h_step_hyp_21250 (h_step_hyp_21250 t1 t2) h_step_hyp_53408)).2
    rw [h_log_height_hyp, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact h_step_hyp_44512 (by push_cast [Nat.cast_sub h_le_hyp_1128]; ring) h'
  have hp0 : 0 < p := hp1
  have hCF : WittSubspaceNs396 a (a * N) IsPrimeAbsMemPred := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [sumDef_264.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact sumDef_264.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [sumDef_264.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have h_eq_hyp_3324 := hCF.mvpoly_poly_deriv_mem_lem
  have h_eq_hyp_1674 := hCF.val_iff_lem_160
  have h_deriv_eq_hyp_20 : (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred)).IsHomogeneous δ := by
    have h' := hres sumDef_264 h_eq_hyp_3324.1 h_eq_hyp_3324.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [h_le_hyp_1958, hN1]; ring] at h'
  have h_eq_hyp_9826 := weighted_homog_prop_lem hCF
  have val_fld_3716 : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).coeff 1 =
      ∑ j, mvpolyPolyDef_518 K (MvPolynomial.pderiv j (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred) ^ p) * MvPolynomial.X (j, 1) + mvpolyPolyDef_518 K C0 := by
    rw [hw1, mvpoly_poly_eq_lem_2566, h_le_hyp_1668]
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred)) =
        ξ (0, 0) ^ (a * N) * linearRecurrenceDef_156 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvpolyPolyDef_518 K (MvPolynomial.pderiv 1 (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred))) =
        ξ (0, 0) ^ (a * N - a) * linearRecurrenceDef_156 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvpolyPolyDef_518 K (MvPolynomial.pderiv 2 (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred))) =
        ξ (0, 0) ^ (a * N - 1) * linearRecurrenceDef_156 (matrix_det_sum_eq_lem G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvpolyPolyDef_518 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * linearRecurrenceDef_156 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [mvpoly_poly_eq_lem_1778 hCF ξ hx, hG]
    · rw [mvpoly_poly_deriv_eq_lem_198, mvpoly_poly_eq_lem_1778 h_eq_hyp_3324 ξ hx, mvpoly_poly_weighted_homog_eq_lem_24, hG]
    · rw [mvpoly_poly_deriv_eq_lem_176, mvpoly_poly_eq_lem_1778 h_eq_hyp_1674 ξ hx, poly_deriv_coeff_eq_lem_4, hG]
    · rw [mvpoly_poly_eq_lem_438 h_eq_hyp_7590 ξ hx, hc]
    · rw [mvpoly_poly_eq_lem_1546 h_deriv_eq_hyp_20 ξ hx, hΔ]
  have h_zmod_eq_hyp_14 : mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred))) -
      mvpolyPolyDef_988 a artin_galois_le_lem_2990 b * mvpolyPolyDef_518 K (MvPolynomial.pderiv 1 (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred)) = mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred) * mvpolyPolyDef_988 a (δ - a * N) hb1 := by
    apply witt_subspace_eq_of_mvpoly_poly_lem_198 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, mvpolyPolyMvpolyDef_202, -, -, h_eq_hyp_5196⟩ := ev ξ hx
    have h_step_hyp_45892 := congrArg (fun u => linearRecurrenceDef_156 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_step_hyp_3680
    simp only [witt_subspace_eq_lem_256, witt_subspace_eq_lem_2720, mvpoly_poly_weighted_homog_ne_zero_lem] at h_step_hyp_45892
    rw [map_sub, map_mul, map_mul, h_eq_hyp_5196, mvpolyPolyMvpolyDef_202, e0, mvpoly_poly_eq_lem_156 h_le_hyp_5800 ξ hx, mvpoly_poly_eq_lem_156 h_step_hyp_59098 ξ hx]
    have linear_recurrence_eq_lem_486 : ξ (0, 0) ^ artin_galois_le_lem_2990 * ξ (0, 0) ^ (a * N - a) = ξ (0, 0) ^ δ := by rw [← pow_add, val_fld_4034]
    have linear_recurrence_eq_lem_500 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (δ - a * N) = ξ (0, 0) ^ δ := by
      rw [← pow_add, Nat.add_sub_cancel' h_step_hyp_44218]
    linear_combination ξ (0, 0) ^ δ * h_step_hyp_45892 -
      (linearRecurrenceDef_156 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        linearRecurrenceDef_156 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * linear_recurrence_eq_lem_486 -
      (linearRecurrenceDef_156 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        linearRecurrenceDef_156 hb1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * linear_recurrence_eq_lem_500
  have hB1 : mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred))) ^ p * mvpolyPolyDef_988 a D q -
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * mvpolyPolyDef_988 a artin_galois_le_lem_2990 b ^ p * mvpolyPolyDef_988 a (D - (a + 1) * p) qs * mvpolyPolyDef_518 K C0 -
      mvpolyPolyDef_988 a (p * δ + D) R = mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred) * mvpolyPolyDef_988 a (p * δ + D - a * N) h1 := by
    apply witt_subspace_eq_of_mvpoly_poly_lem_198 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, -, polynomialRingsDef_244, h_eq_hyp_5196⟩ := ev ξ hx
    have h_step_hyp_45892 := congrArg (fun u => linearRecurrenceDef_156 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_step_hyp_26740
    simp only [witt_subspace_eq_lem_256, witt_subspace_eq_lem_2720, witt_subspace_eq_lem_2192, mvpoly_poly_weighted_homog_ne_zero_lem, Polynomial.eval_pow] at h_step_hyp_45892
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [h_eq_hyp_5196, e0, polynomialRingsDef_244, mvpoly_poly_eq_lem_156 hq ξ hx, mvpoly_poly_eq_lem_156 h_le_hyp_5800 ξ hx, mvpoly_poly_eq_lem_156 h_step_hyp_13044 ξ hx, mvpoly_poly_eq_lem_156 h_mem_hyp_1210 ξ hx,
      mvpoly_poly_eq_lem_156 h_step_hyp_8280 ξ hx]
    have linear_recurrence_eq_lem_486 : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ D = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_mul, ← pow_add, mul_comm δ p]
    have linear_recurrence_eq_lem_500 : ξ (0, 0) ^ p * (ξ (0, 0) ^ artin_galois_le_lem_2990) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * ξ (0, 0) ^ (p * (a * N)) =
        ξ (0, 0) ^ (p * δ + D) := by
      rw [← val_fld_2760]
      ring
    have linear_recurrence_eq_lem_320 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - a * N) = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D) * h_step_hyp_45892 +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * linearRecurrenceDef_156 q (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * linear_recurrence_eq_lem_486 -
      (linearRecurrenceDef_156 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        linearRecurrenceDef_156 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        linearRecurrenceDef_156 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * linear_recurrence_eq_lem_500 -
      (linearRecurrenceDef_156 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        linearRecurrenceDef_156 h1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * linear_recurrence_eq_lem_320
  have val_fld_2436 : mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred))) ^ p * mvpolyPolyDef_988 a (D - 2 * p) core_arithmetic_eq_lem_856 -
      mvpolyPolyDef_988 a artin_galois_le_lem_2990 b ^ p * mvpolyPolyDef_988 a (D - (a + 1) * p) qs * mvpolyPolyDef_518 K (MvPolynomial.pderiv 2 (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred)) ^ p -
      mvpolyPolyDef_988 a (p * δ + D - 2 * p) R' = mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred) * mvpolyPolyDef_988 a (p * δ + D - 2 * p - a * N) h2 := by
    apply witt_subspace_eq_of_mvpoly_poly_lem_198 ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, complexAnalyticDef_58, -, h_eq_hyp_5196⟩ := ev ξ hx
    have h_step_hyp_45892 := congrArg (fun u => linearRecurrenceDef_156 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) h_log_height_hyp
    simp only [witt_subspace_eq_lem_256, witt_subspace_eq_lem_2720, witt_subspace_eq_lem_2192, mvpoly_poly_weighted_homog_ne_zero_lem, Polynomial.eval_pow] at h_step_hyp_45892
    simp only [map_sub, map_mul, map_pow]
    rw [h_eq_hyp_5196, e0, complexAnalyticDef_58, mvpoly_poly_eq_lem_156 h_step_hyp_56210 ξ hx, mvpoly_poly_eq_lem_156 h_le_hyp_5800 ξ hx, mvpoly_poly_eq_lem_156 h_step_hyp_13044 ξ hx, mvpoly_poly_eq_lem_156 h_step_hyp_53408 ξ hx,
      mvpoly_poly_eq_lem_156 h_eq_hyp_4844 ξ hx]
    have linear_recurrence_eq_lem_486 : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ (D - 2 * p) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have linear_recurrence_eq_lem_500 : (ξ (0, 0) ^ artin_galois_le_lem_2990) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * (ξ (0, 0) ^ (a * N - 1)) ^ p =
        ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← val_fld_6084]
      ring
    have linear_recurrence_eq_lem_320 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - 2 * p - a * N) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D - 2 * p) * h_step_hyp_45892 +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * linearRecurrenceDef_156 core_arithmetic_eq_lem_856 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * linear_recurrence_eq_lem_486 -
      (linearRecurrenceDef_156 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        linearRecurrenceDef_156 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        linearRecurrenceDef_156 (matrix_det_sum_eq_lem G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p) * linear_recurrence_eq_lem_500 -
      (linearRecurrenceDef_156 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        linearRecurrenceDef_156 h2 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * linear_recurrence_eq_lem_320
  have h_step_hyp_35898 : mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred))) ^ p = mvpolyPolyDef_988 a artin_galois_le_lem_2990 b ^ p * mvpolyPolyDef_518 K (MvPolynomial.pderiv 1 (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred)) ^ p + mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred) ^ p * mvpolyPolyDef_988 a (δ - a * N) hb1 ^ p := by
    rw [show mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred))) = mvpolyPolyDef_988 a artin_galois_le_lem_2990 b * mvpolyPolyDef_518 K (MvPolynomial.pderiv 1 (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred)) + mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred) * mvpolyPolyDef_988 a (δ - a * N) hb1 by linear_combination h_zmod_eq_hyp_14, add_pow_char, mul_pow, mul_pow]
  have h_mvpoly_poly_hyp_76 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).coeff 1 - mvpolyPolyDef_518 K (MvPolynomial.pderiv 1 (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred)) ^ p * mvpolyPolyDef_1242 p a - mvpolyPolyDef_518 K (MvPolynomial.pderiv 2 (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred)) ^ p * PolynomialRingsNs120 p - MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * mvpolyPolyDef_518 K C0 =
      ((a * N : ℕ) : CoreArithmeticNs626 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred) ^ p := by
    rw [val_fld_3716]
    exact mvpoly_poly_deriv_eq_lem_132 C0 h_eq_hyp_9826
  have key : mvpolyPolyDef_518 K (MvPolynomial.rename ![(0 : Fin 3), 2] (tensor_liouville_le_lem_2 IsPrimeAbsMemPred (derivative IsPrimeAbsMemPred))) ^ p * (mvpolyPolyDef_988 a D q + mvpolyPolyDef_988 a (D - (a + 1) * p) qs * mvpolyPolyDef_1242 p a + mvpolyPolyDef_988 a (D - 2 * p) core_arithmetic_eq_lem_856 * PolynomialRingsNs120 p) =
      mvpolyPolyDef_988 a (p * δ + D) R + mvpolyPolyDef_988 a (p * δ + D - 2 * p) R' * PolynomialRingsNs120 p + mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred) * (mvpolyPolyDef_988 a (p * δ + D - a * N) h1 + mvpolyPolyDef_988 a (p * δ + D - 2 * p - a * N) h2 * PolynomialRingsNs120 p) +
      mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred) ^ p * (mvpolyPolyDef_988 a (δ - a * N) hb1 ^ p * mvpolyPolyDef_988 a (D - (a + 1) * p) qs * mvpolyPolyDef_1242 p a - ((a * N : ℕ) : CoreArithmeticNs626 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * mvpolyPolyDef_988 a artin_galois_le_lem_2990 b ^ p * mvpolyPolyDef_988 a (D - (a + 1) * p) qs) +
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).coeff 1 * (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * mvpolyPolyDef_988 a artin_galois_le_lem_2990 b ^ p * mvpolyPolyDef_988 a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + PolynomialRingsNs120 p * val_fld_2436 + (mvpolyPolyDef_988 a (D - (a + 1) * p) qs * mvpolyPolyDef_1242 p a) * h_step_hyp_35898 - (mvpolyPolyDef_988 a artin_galois_le_lem_2990 b ^ p * mvpolyPolyDef_988 a (D - (a + 1) * p) qs) * h_mvpoly_poly_hyp_76
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : CoreArithmeticNs626 K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) m →
        φ.IsWeightedHomogeneous (mvpolyPolyDef_388 a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : CoreArithmeticNs626 K) ^ n).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (n * mvpolyPolyDef_388 a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (mvpolyPolyDef_388 a p) v).pow n
    have h_mem_hyp_3354 : (MvPolynomial.C (a : K) : CoreArithmeticNs626 K) = (a : CoreArithmeticNs626 K) := map_natCast _ _
    have hS1 : (mvpolyPolyDef_1242 p a : CoreArithmeticNs626 K).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (p + p * a) := by
      rw [mvpolyPolyDef_1242, ← h_mem_hyp_3354, ← pow_one (MvPolynomial.X ((1 : Fin 3), (1 : Fin 2)) : CoreArithmeticNs626 K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : CoreArithmeticNs626 K)]
      exact (wt (by simp [mvpolyPolyDef_388, complexAnalyticDef_128]) ((hX (0, 0) p).mul (hX (1, 1) 1))).sub
        (wt (by simp [mvpolyPolyDef_388, complexAnalyticDef_128] <;> ring) (((MvPolynomial.isWeightedHomogeneous_C (mvpolyPolyDef_388 a p) (a : K)).mul
          (hX (1, 0) p)).mul (hX (0, 1) 1)))
    have val_fld_5822 : (PolynomialRingsNs120 p : CoreArithmeticNs626 K).IsWeightedHomogeneous (mvpolyPolyDef_388 a p) (2 * p) := by
      rw [PolynomialRingsNs120, ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : CoreArithmeticNs626 K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : CoreArithmeticNs626 K)]
      exact (wt (by simp [mvpolyPolyDef_388, complexAnalyticDef_128] <;> ring) ((hX (0, 0) p).mul (hX (2, 1) 1))).sub
        (wt (by simp [mvpolyPolyDef_388, complexAnalyticDef_128] <;> ring) ((hX (2, 0) p).mul (hX (0, 1) 1)))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((weighted_homog_prop_lem_34 p h_step_hyp_13044).mul hS1)
    have matrix_linear_eq_lem_9940 := wt (n := D) (by omega) ((weighted_homog_prop_lem_34 p h_step_hyp_56210).mul val_fld_5822)
    exact ((weighted_homog_prop_lem_34 p hq).add e2).add matrix_linear_eq_lem_9940
  ·
    obtain ⟨A1, hA1⟩ := mvpoly_poly_dvd_lem_14 h_step_hyp_57186.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := mvpoly_poly_dvd_lem_14 h_step_hyp_57186.2 (D + k) (e := p * δ + D - 2 * p) (by push_cast [Nat.cast_sub h_le_hyp_816]; linarith)
    rw [key, hA1, hA2]
    have m0 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).coeff 1} := Ideal.subset_span (Set.mem_insert _ _)
    have h_step_hyp_24048 : mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h_witt_mvpoly_hyp : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).coeff 1 ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), mvpolyPolyDef_518 K (mvpolyPolyMvpolyDef_416 IsPrimeAbsMemPred), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_84 p K) (mvpolyPolyMvpolyDef_416 IsNormExistsPred56)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_step_hyp_24048))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_step_hyp_24048 p hp0))) (Ideal.mul_mem_right _ _ h_witt_mvpoly_hyp)
  ·
    intro ξ h_step_hyp_17072 h_step_hyp_34906 hx _ h_eq_hyp_1778 hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, h_step_hyp_17072, h_step_hyp_34906, mul_zero, zero_mul, add_zero,
      zero_pow hp0.ne'] at hk'
    rw [mvpoly_poly_eq_lem_156 h_mem_hyp_1210 ξ hx, mvpoly_poly_eq_lem_156 h_step_hyp_53408 ξ hx] at hk'
    apply h_eq_hyp_1778
    have h_step_hyp_61424 : ξ (0, 0) ^ (p * δ + D - 2 * p) ≠ 0 := pow_ne_zero _ hx
    have hX2 : ξ (0, 0) ^ (2 * p) ≠ 0 := pow_ne_zero _ hx
    have linear_recurrence_eq_lem_844 : ξ (0, 0) ^ (p * δ + D) = ξ (0, 0) ^ (p * δ + D - 2 * p) * ξ (0, 0) ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [linear_recurrence_eq_lem_844] at hk'
    have h5 : ξ (0, 0) ^ (p * δ + D - 2 * p) * (ξ (0, 0) ^ (2 * p) * linearRecurrenceDef_156 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        linearRecurrenceDef_156 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * MvPolynomial.eval ξ (PolynomialRingsNs120 p)) = 0 := by
      linear_combination -hk'
    have core_arithmetic_eq_lem_23628 := (mul_eq_zero.mp h5).resolve_left h_step_hyp_61424
    field_simp
    linear_combination core_arithmetic_eq_lem_23628

end Arithmetic2.D
