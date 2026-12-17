module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2
public import Proofs.NumberField.NumberFieldValuationMatrixEq4

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem le_of_number_field_mvpoly_lem_4 (h_step_50127 : valuationMvpolyPolyDef_2) {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (μ : ℕ) (x₀ x : Fin 2 → M)
    (Q : Polynomial (MvPolynomial (Fin 2) M)) (y : M) (hQ : Q.Monic)
    (hint : ∀ k, w'.valuation M (x₀ k) ≤ 1 ∧ w'.valuation M (x k) ≤ 1)
    (hcoeff : ∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff s) ≤ 1)
    (aux_sym_8976 : ∀ i (s : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff s ≠ 0 →
        (Q.natDegree - i) * μ ≤ s 0 + s 1)
    (aux_sym_5102 : (Q.map (MvPolynomial.eval x)).eval y = 0) (ϖ : M) (hϖ : ϖ ≠ 0)
    (h_step_18966 : ∀ k, w'.valuation M ((x k - x₀ k) ^ 2) ≤ w'.valuation M ϖ) (hy : y ≠ 0) :
    (μ : ℝ) * aux_sym_7900 w' ϖ ≤ 2 * aux_sym_7900 w' y := by
  set f : WithZero (Multiplicative ℤ) →*₀ NNReal := WithZeroMulInt.toNNReal (e := 2) two_ne_zero
  have hf : Monotone f := (WithZeroMulInt.toNNReal_strictMono (e := 2) one_lt_two).monotone
  set v : Valuation M NNReal := (w'.valuation M).map f hf
  have aux_sym_6589 : ∀ a : M, v a = f (w'.valuation M a) := fun _ => rfl
  have h_step_22516 : ∀ a : M, w'.valuation M a ≤ 1 → v a ≤ 1 := fun a ha => by
    rw [aux_sym_6589, ← map_one f]; exact hf ha
  have h_step_9445 := h_step_50127 M v μ (fun _ => 1) x₀ x Q y (fun _ => one_pos) hQ
    (fun k => ⟨h_step_22516 _ (hint k).1, h_step_22516 _ (hint k).2⟩) (fun i s => h_step_22516 _ (hcoeff i s))
    (fun i s hs => by simpa using aux_sym_8976 i s hs) aux_sym_5102
  simp only [Nat.cast_one, div_one, NNReal.rpow_one] at h_step_9445
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := fun k => v (x k - x₀ k))
  rw [← hk₀] at h_step_9445
  have hd : v (x k₀ - x₀ k₀) ^ 2 ≤ v ϖ := by
    rw [← map_pow, aux_sym_6589, aux_sym_6589]; exact hf (h_step_18966 k₀)
  have hsq : v y ^ 2 ≤ v ϖ ^ μ :=
    calc v y ^ 2 ≤ (v (x k₀ - x₀ k₀) ^ μ) ^ 2 := pow_le_pow_left₀ (by positivity) h_step_9445 2
      _ = (v (x k₀ - x₀ k₀) ^ 2) ^ μ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ v ϖ ^ μ := pow_le_pow_left₀ (by positivity) hd μ
  have hR : ((v y : ℝ)) ^ 2 ≤ ((v ϖ : ℝ)) ^ μ := by exact_mod_cast hsq
  rw [aux_sym_6589, aux_sym_6589, eq_of_number_field_lem_16 w' y hy, eq_of_number_field_lem_16 w' ϖ hϖ,
    ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
    zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hR
  have aux_sym_5944 : (μ : ℤ) * aux_sym_7900 w' ϖ ≤ 2 * aux_sym_7900 w' y := by push_cast at hR; linarith
  exact_mod_cast aux_sym_5944

end AuxNs3019
