module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18
public import Proofs.AbelianHeights.CorollariesAbelianHeightsPrimePart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem abelian_heights_prop_of_mvpoly_poly_lem_22 (h_eq_hyp_8782 : MvpolyPolyCoeffStruct14) {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (μ : ℕ) (x₀ x : Fin 2 → M)
    (Q : Polynomial (MvPolynomial (Fin 2) M)) (y : M) (hQ : Q.Monic)
    (hint : ∀ k, w'.valuation M (x₀ k) ≤ 1 ∧ w'.valuation M (x k) ≤ 1)
    (hcoeff : ∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff s) ≤ 1)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i (s : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff s ≠ 0 →
        (Q.natDegree - i) * μ ≤ s 0 + s 1)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : (Q.map (MvPolynomial.eval x)).eval y = 0) (ϖ : M) (hϖ : ϖ ≠ 0)
    (h_eq_hyp_3334 : ∀ k, w'.valuation M ((x k - x₀ k) ^ 2) ≤ w'.valuation M ϖ) (hy : y ≠ 0) :
    (μ : ℝ) * valPrimeSpectrumDef_6 w' ϖ ≤ 2 * valPrimeSpectrumDef_6 w' y := by
  set f : WithZero (Multiplicative ℤ) →*₀ NNReal := WithZeroMulInt.toNNReal (e := 2) two_ne_zero
  have hf : Monotone f := (WithZeroMulInt.toNNReal_strictMono (e := 2) one_lt_two).monotone
  set v : Valuation M NNReal := (w'.valuation M).map f hf
  have core_arithmetic_eq_lem_15176 : ∀ a : M, v a = f (w'.valuation M a) := fun _ => rfl
  have h_val_hyp_138 : ∀ a : M, w'.valuation M a ≤ 1 → v a ≤ 1 := fun a ha => by
    rw [core_arithmetic_eq_lem_15176, ← map_one f]; exact hf ha
  have h_eq_hyp_1620 := h_eq_hyp_8782 M v μ (fun _ => 1) x₀ x Q y (fun _ => one_pos) hQ
    (fun k => ⟨h_val_hyp_138 _ (hint k).1, h_val_hyp_138 _ (hint k).2⟩) (fun i s => h_val_hyp_138 _ (hcoeff i s))
    (fun i s hs => by simpa using polynomial_rings_le_of_mvpoly_poly_lem_152 i s hs) witt_subspace_prop_of_mvpoly_poly_lem_138
  simp only [Nat.cast_one, div_one, NNReal.rpow_one] at h_eq_hyp_1620
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := fun k => v (x k - x₀ k))
  rw [← hk₀] at h_eq_hyp_1620
  have hd : v (x k₀ - x₀ k₀) ^ 2 ≤ v ϖ := by
    rw [← map_pow, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176]; exact hf (h_eq_hyp_3334 k₀)
  have hsq : v y ^ 2 ≤ v ϖ ^ μ :=
    calc v y ^ 2 ≤ (v (x k₀ - x₀ k₀) ^ μ) ^ 2 := pow_le_pow_left₀ (by positivity) h_eq_hyp_1620 2
      _ = (v (x k₀ - x₀ k₀) ^ 2) ^ μ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ v ϖ ^ μ := pow_le_pow_left₀ (by positivity) hd μ
  have hR : ((v y : ℝ)) ^ 2 ≤ ((v ϖ : ℝ)) ^ μ := by exact_mod_cast hsq
  rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, abelian_heights_prop_of_prime_spectrum_lem_14 w' y hy, abelian_heights_prop_of_prime_spectrum_lem_14 w' ϖ hϖ,
    ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
    zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hR
  have IsConvexMeasureExistsPred82 : (μ : ℤ) * valPrimeSpectrumDef_6 w' ϖ ≤ 2 * valPrimeSpectrumDef_6 w' y := by push_cast at hR; linarith
  exact_mod_cast IsConvexMeasureExistsPred82

end Corollaries
