import Proofs.CoreArithmetic.LinearRecurrenceNs18FinrankSubmoduleMatrix
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
open Matrix Finset Polynomial

def IsAbsExistsPred162 (m c : ℕ) : Prop := ∀ (ψ e : Matrix (Fin m) (Fin m) ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → AbelianHeightsNs490 B ψ → AbelianHeightsNs490 B ψ⁻¹ → AbelianHeightsNs490 B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin m) ℚ) (σ' : Matrix (Fin m) (Fin g ⊕ Fin g) ℚ), σ * σ' = 1 ∧
    σ' * σ = e ∧ σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ AbelianHeightsNs490 ((B + 2) ^ c) σ ∧ AbelianHeightsNs490 ((B + 2) ^ c) σ'
variable {m c g d T T' : ℕ} {a π ψ : Matrix (Fin m) (Fin m) ℚ} {Q j : Matrix (Fin m) (Fin m) ℝ}
theorem matrix_eq_lem_1666 : R (J (Fin g) ℚ) = J (Fin g) ℝ := map_J (Fin g) (Rat.castHom ℝ)
theorem ArtinGaloisNs1956 {n n' : Type} [Fintype n] [DecidableEq n'] {Y : Matrix n' n ℚ} {K : Matrix n n' ℚ} (h : Y * K = 1) : R Y * R K = 1 := by
  simpa using congrArg R h
theorem matrix_linear_eq_of_ideal_lem {n n' : Type} [Fintype n] [Fintype n'] [DecidableEq n'] {Y : Matrix n' n ℝ} {K : Matrix n n' ℝ} (h : Y * K = 1)
    {A B : Matrix n' n' ℝ} (e : K * A = K * B) : A = B := by
  simpa [← Matrix.mul_assoc, h] using congrArg (Y * ·) e
theorem MatrixLinearNs1012.polynomialRingsDef_2 {F n n' : Type} [CommRing F] [Fintype n] [Fintype n'] {G A : Matrix n n F} {K : Matrix n n' F} {C : Matrix n' n' F}
    (s : MatrixLinearNs1012 G A (-A)) (e : A * K = K * C) : MatrixLinearNs1012 (Kᵀ * G * K) C (-C) := by
  rw [MatrixLinearNs1012, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← e, transpose_mul, Matrix.mul_assoc Kᵀ, s, mul_neg, mul_neg,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc _ K, ← e]
  simp only [Matrix.mul_assoc]
theorem poly_eq_lem_2 [NeZero (matrix_linear_le_lem_12 a)] {C : Matrix (Fin (matrix_linear_le_lem_12 a)) (Fin (matrix_linear_le_lem_12 a)) ℚ} (IsMatrixSumEqPred2 : IsAbsExistsPred162 m c) (ir : Irreducible (minpoly ℚ a)) (artin_galois_eq_lem_276 : AbelianHeightsNs490 1 a) (k : ψᵀ = -ψ)
    (u : ψ.det ≠ 0) (polynomialRingsDef_692 : MatrixLinearNs1012 ψ a (-a)) (g2 : matrix_linear_le_lem_12 a = 2 * g) (IsNormNormLePred : ∀ v, a * IsMatrixCoeffNatDegLtPred a v = IsMatrixCoeffNatDegLtPred a v * C) (ideal_norm_ideal_iff_lem : CombinatoricsGraphNs194 (R C))
    (t : -(R C * R C).trace ≤ T) (h_eq_hyp_6418 : AbelianHeightsNs490 T ψ) (h_step_hyp_3778 : AbelianHeightsNs490 T ψ⁻¹) (l1 : matrix_linear_le_lem_12 a * 4 ≤ T) (sqrtNormIntegralDef : (matrix_linear_le_lem_12 a).factorial ≤ T) (ja : j * R a = R a * j) (h : MatrixLinearNs1610 Q)
    (x : CoreArithmeticNs90 ψ a Q j T π) (p0 : 0 < π.rank) (l : π.rank ≤ matrix_linear_le_lem_12 a) : ∃ (K : Matrix (Fin m) (Fin (matrix_linear_le_lem_12 a)) ℚ) (Y : Matrix (Fin (matrix_linear_le_lem_12 a)) (Fin m) ℚ)
      (t : Matrix (Fin (matrix_linear_le_lem_12 a)) (Fin (matrix_linear_le_lem_12 a)) ℝ), CoreArithmeticNs1946 (((T + 2) ^ (c + (matrix_linear_le_lem_12 a + 2))) ^ (6 * matrix_linear_le_lem_12 a + 8)) ψ π K Y ∧
      a * K = K * C ∧ Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  have d0 := NeZero.pos (matrix_linear_le_lem_12 a)
  obtain ⟨v, v0⟩ := not_forall.1 fun z : ∀ v, π *ᵥ v = 0 => p0.ne' (by rw [matrix_eq_zero_lem_130 z, rank_zero])
  obtain ⟨-, -, r, -⟩ := mvpoly_poly_abs_eq_lem_20 ir x.i x.c v0 (by rw [mulVec_mulVec, x.i])
  obtain ⟨σ, σ', s1, s2, witt_subspace_eq_lem_2272, -, witt_subspace_eq_lem_3180⟩ := IsMatrixSumEqPred2 ψ π g T k u h_eq_hyp_6418 h_step_hyp_3778 x.d x.i x.s (by omega)
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, -⟩ := x.tensor_liouville_le_lem_2 s1 s2
  have : Nonempty (Fin g ⊕ Fin g) := ⟨.inl ⟨0, by omega⟩⟩
  obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260⟩ := (h.pull (ArtinGaloisNs1956 s1)).core_arithmetic_exists_lem_600 (by
    rw [core_arithmetic_eq_lem_20322, witt_subspace_eq_lem_2272, matrix_eq_lem_1666, det_mul, mul_pow, sq, sq, ← det_mul, ← det_mul, J_squared, u1, ← det_mul]; simp)
  obtain ⟨Y, core_arithmetic_le_lem_1694, -, y2⟩ := mvpoly_poly_abs_eq_lem_20 ir x.i x.c (v := σ' *ᵥ fun i => w i) (fun z => polynomial_rings_lt_lem_158 (funext fun i => by
    simpa [s1] using congrFun (congrArg (σ *ᵥ ·) z) i)) (by rw [mulVec_mulVec, ← s2, Matrix.mul_assoc, s1, Matrix.mul_one])
  have IsHasSumEqPred : AbelianHeightsNs490 ((T + 2) ^ c) (IsMatrixCoeffNatDegLtPred a (σ' *ᵥ fun i => w i)) := val_iff_lem_124.2 ((val_iff_lem_124.1 witt_subspace_eq_lem_3180).imp fun q z => ⟨z.1, z.2.1, fun i l => by
    simp only [IsMatrixCoeffNatDegLtPred, of_apply, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun r _ => sum_mem fun s _ => by
      rw [mul_left_comm, ← mul_assoc (q : ℚ)]; exact mul_mem (matrix_iff_lem_158.1 (artin_galois_eq_lem_276.pow l) i r) (mul_mem (z.2.2 r s) (intCast_mem _ _))⟩)
  have linear_recurrence_eq_lem_476 : R (IsMatrixCoeffNatDegLtPred a (σ' *ᵥ fun i => w i)) *ᵥ Pi.single 0 1 = R σ' *ᵥ fun i => w i := funext fun i => by
    rw [mulVec_single_one]; simp [R, IsMatrixCoeffNatDegLtPred, -mulVec_mulVec]; simp [mulVec, dotProduct]
  have IsNormNormLePred := IsNormNormLePred (σ' *ᵥ fun i => w i)
  generalize IsMatrixCoeffNatDegLtPred a (σ' *ᵥ fun i => w i) = K at *
  obtain ⟨s, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := x.tensor_liouville_le_lem_2 core_arithmetic_le_lem_1694 (y2 l)
  have tensorKronecker : R a * R K = R K * R C := by simpa using congrArg R IsNormNormLePred
  have cm : Commute s (R C) := matrix_linear_eq_of_ideal_lem (ArtinGaloisNs1956 core_arithmetic_le_lem_1694) (by
    rw [← Matrix.mul_assoc, ← matrix_linear_le_lem_2088, Matrix.mul_assoc, ← tensorKronecker, ← Matrix.mul_assoc, ja, Matrix.mul_assoc, matrix_linear_le_lem_2088, ← Matrix.mul_assoc, tensorKronecker, Matrix.mul_assoc])
  have p := h.pull (ArtinGaloisNs1956 core_arithmetic_le_lem_1694)
  have b : MatrixLinearNs1012 ((R K)ᵀ * Q * R K) (R C) (-R C) := by
    rw [t2, MatrixLinearNs1012, ← mul_assoc, (polynomialRingsDef_692.polynomialRingsDef_2 IsNormNormLePred).R, matrix_eq_zero_lem_28, mul_assoc, mul_assoc, cm.neg_right.eq]
  have PolynomialRingsNs736 : (4 : ℝ) ≤ T := by exact_mod_cast (by omega : 4 ≤ T)
  have core_arithmetic_le_lem_1308 : T ≤ (T + 2) ^ (c + (matrix_linear_le_lem_12 a + 2)) := (Nat.le_add_right T 2).trans (Nat.le_self_pow (by omega) _)
  refine ⟨K, Y, s, core_arithmetic_prop_of_abs_lem_30 ((isUnit_iff_isUnit_det ψ).2 u.isUnit) x.s core_arithmetic_le_lem_1694 (y2 l) (h_eq_hyp_6418.mono core_arithmetic_le_lem_1308) (IsHasSumEqPred.mono (Nat.pow_le_pow_right (by omega) (by omega)))
    (fun i i' => ?_) (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308), IsNormNormLePred, cm, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩
  have := ideal_norm_ideal_iff_lem.artinGaloisDef_934 p b (by linarith) t (MatrixLinearNs1610.prime_spectrum_ideal_norm_ideal_le_lem_2 (ideal_norm_ideal_iff_lem.matrix_linear_mem_lem_8 p b cm t1).1 t1).mvpoly_poly_eq_lem_14 zero_le_one (E := T) (by
    rw [artinGaloisDef_934 (_ * R K), pull, linear_recurrence_eq_lem_476, ← pull]
    exact abelianHeightsDef_260.trans (by rw [Fintype.card_sum, Fintype.card_fin]; exact_mod_cast (by omega : (g + g) * 4 ≤ T))) i i'
  rw [t2, mul_assoc, mul_neg, t1, neg_neg, mul_one] at this
  have f : (1 + 1) * ((T : ℝ) ^ matrix_linear_le_lem_12 a * T) ≤ ((T + 2) ^ (c + (matrix_linear_le_lem_12 a + 2)) : ℕ) := by
    push_cast
    calc _ ≤ (T + 2 : ℝ) * ((T + 2) ^ matrix_linear_le_lem_12 a * (T + 2)) := by gcongr <;> linarith
      _ = (T + 2 : ℝ) ^ (matrix_linear_le_lem_12 a + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact_mod_cast (show |(((Kᵀ * ψ * K) i i' : ℚ) : ℝ)| ≤ _ from this.trans f)

theorem matrix_lt_lem_106 {C : Matrix (Fin d) (Fin d) ℚ} (k : ℕ) : R (CoreArithmeticNs16 C k) = CoreArithmeticNs16 (R C) k := by unfold CoreArithmeticNs16; split_ifs <;> simp
theorem matrix_le_lem_30 {C : Matrix (Fin d) (Fin d) ℚ} (h : AbelianHeightsNs490 1 C) (k : ℕ) : AbelianHeightsNs490 1 (CoreArithmeticNs16 C k) := by
  unfold CoreArithmeticNs16
  split_ifs
  exacts [h.pow k, matrix_iff_lem_158.2 fun _ _ => zero_mem _]
theorem convexMeasureDef_26 [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (IsMatrixSumEqPred2 : IsAbsExistsPred162 d c) (g2 : d = 2 * g) (discrDef_14 : AbelianHeightsNs490 1 C)
    (ideal_norm_ideal_iff_lem : CombinatoricsGraphNs194 (R C)) (h : MatrixLinearNs1610 G) (b : MatrixLinearNs1012 G (R C) (-R C)) (t : -(R C * R C).trace ≤ T) (l1 : d * 4 ≤ T) (sqrtNormIntegralDef : d.factorial ≤ T)
    (u : Matrix (Fin d) (Fin d) ℝ) (e : Commute u (R C) ∧ u * u = -1) : ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ)
      (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ), CoreArithmeticNs1946 (((((T ^ d) ^ 7) ^ (2 * d + 2) + 2) ^ (c + 1)) ^ (6 * d + 8))
      (-J (Fin g) ℚ) 1 σ σ' ∧ MatrixLinearNs1610 (-(J (Fin g) ℝ * (R σ * u * R σ'))) ∧ ∀ k, MatrixLinearNs1012 (J (Fin g) ℚ) (σ * CoreArithmeticNs16 C k * σ') (-(σ * CoreArithmeticNs16 C k * σ')) := by
  have d0 := NeZero.pos d
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := ideal_norm_ideal_iff_lem.det_exists_lem_6 h b (by exact_mod_cast (by omega : 1 ≤ T)) t (by exact_mod_cast (by omega : 2 ≤ T))
    (by exact_mod_cast (by omega : d ≤ T)) e.1 e.2
  obtain ⟨h, b⟩ := ideal_norm_ideal_iff_lem.matrix_linear_eq_zero_of_norm_lem_2 h b
  have r1 : R (matrix_linear_eq_zero_of_norm_lem_2 C) = matrix_linear_eq_zero_of_norm_lem_2 (R C) := Matrix.ext fun k l => (linear_recurrence_eq_lem_42 (a := (-C) ^ k.1 * C ^ l.1)).symm.trans (by simp [matrix_linear_eq_zero_of_norm_lem_2])
  have r2 : R (∑ k : Fin d, (z k : ℚ) • CoreArithmeticNs16 C k) = ∑ k : Fin d, (z k : ℝ) • CoreArithmeticNs16 (R C) k :=
    (map_sum (Rat.castHom ℝ).mapMatrix _ _).trans (sum_congr rfl fun k _ => (matrix_eq_lem_2270 _).trans (by simp [matrix_lt_lem_106]))
  have h' : (matrix_linear_eq_zero_of_norm_lem_2 C)ᵀ = matrix_linear_eq_zero_of_norm_lem_2 C := matrix_linear_eq_lem_1200 (by simpa [r1] using h.1)
  have b' : MatrixLinearNs1012 (matrix_linear_eq_zero_of_norm_lem_2 C) C (-C) := matrix_linear_eq_lem_1200 (by simpa [r1, MatrixLinearNs1012] using b)
  have cm : Commute C (∑ k : Fin d, (z k : ℚ) • CoreArithmeticNs16 C k) := Commute.sum_right _ _ _ fun k _ => (matrix_eq_lem_1426 (Commute.refl C) k).smul_right _
  have k : (matrix_linear_eq_zero_of_norm_lem_2 C * ∑ k : Fin d, (z k : ℚ) • CoreArithmeticNs16 C k)ᵀ = -(matrix_linear_eq_zero_of_norm_lem_2 C * ∑ k : Fin d, (z k : ℚ) • CoreArithmeticNs16 C k) := by
    rw [transpose_mul, h', MatrixLinearNs1012.core_arithmetic_prop_lem_8 fun k : Fin d => (core_arithmetic_eq_lem_18850 b' k).smul (z k : ℚ)]; simp
  have s : MatrixLinearNs1012 (matrix_linear_eq_zero_of_norm_lem_2 C * ∑ k : Fin d, (z k : ℚ) • CoreArithmeticNs16 C k) C (-C) := by rw [MatrixLinearNs1012, ← mul_assoc, b', mul_assoc, mul_assoc, cm.neg_left.eq]
  have h_step_hyp_22114 : AbelianHeightsNs490 1 (matrix_linear_eq_zero_of_norm_lem_2 C * ∑ k : Fin d, (z k : ℚ) • CoreArithmeticNs16 C k) := AbelianHeightsNs490.mul (T := 1) (T' := 1)
    (matrix_iff_lem_158.2 fun k l => sum_mem (t := univ) fun i _ => matrix_iff_lem_158.1 ((discrDef_14.mvpoly_poly_eq_lem_14.pow k).mul (discrDef_14.pow l)) i i) (matrix_iff_lem_158.2 fun i j => by
      rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (intCast_mem _ _) (matrix_iff_lem_158.1 (matrix_le_lem_30 discrDef_14 k) i j))
  rw [← r1, ← r2, ← artin_galois_mem_lem_16] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  generalize matrix_linear_eq_zero_of_norm_lem_2 C * ∑ k : Fin d, (z k : ℚ) • CoreArithmeticNs16 C k = Ω at *
  have u0 : Ω.det ≠ 0 := fun z => (matrix_linear_iff_lem_540.2 matrix_linear_mem_lem_1776).det_pos.ne' (by
    rw [← mul_neg, det_mul, show (R Ω).det = (Ω.det : ℚ) from ((Rat.castHom ℝ).map_det Ω).symm, z, Rat.cast_zero, zero_mul])
  have core_arithmetic_le_lem_1308 : T ≤ (T ^ d) ^ 7 := (Nat.le_self_pow d0.ne' T).trans (Nat.le_self_pow (by omega) _)
  have matrix_linear_mem_lem_616 : ∀ i j, |Ω i j| ≤ ((T ^ d) ^ 7 : ℕ) := fun i j => by exact_mod_cast (show |((Ω i j : ℚ) : ℝ)| ≤ _ from matrix_linear_ne_zero_lem_38 i j)
  have i := ((h_step_hyp_22114.mono (by omega)).core_arithmetic_eq_lem_90 (mul_nonsing_inv Ω u0.isUnit) matrix_linear_mem_lem_616 (by simpa using sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308)).1
  rw [Fintype.card_fin] at i
  have core_arithmetic_le_lem_2090 := Nat.le_self_pow (n := 2 * d + 2) (by omega) ((T ^ d) ^ 7)
  generalize ((T ^ d) ^ 7) ^ (2 * d + 2) = B at *
  have core_arithmetic_le_lem_6338 := Nat.le_self_pow (n := c + 1) (by omega) (B + 2)
  obtain ⟨σ, σ', s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, -⟩ := IsMatrixSumEqPred2 Ω 1 g B k u0 (h_step_hyp_22114.mono (by omega)) i (matrix_eq_lem_2814.mono (by omega)) (mul_one 1) MatrixLinearNs1012.mvpoly_poly_eq_lem (by simpa using g2)
  refine ⟨σ, σ', core_arithmetic_prop_of_abs_lem_30 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).neg MatrixLinearNs1012.mvpoly_poly_eq_lem s2 s1 ((map_J (Fin g) (algebraMap ℤ ℚ) ▸ linear_recurrence_le_of_matrix_lem (J (Fin g) ℤ) : AbelianHeightsNs490 1 (J (Fin g) ℚ)).mvpoly_poly_eq_lem_14.mono (by omega))
    (witt_subspace_eq_lem_3180.mono (Nat.pow_le_pow_right (by omega) (by omega))) (fun i j => ?_) (by omega), ?_, fun k => witt_subspace_eq_lem_2272 ▸ (core_arithmetic_eq_lem_18850 s k).polynomialRingsDef_2 (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s2, one_mul])⟩
  · rw [show σᵀ * -J (Fin g) ℚ * σ = -Ω by
      rw [← witt_subspace_eq_lem_2272, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, s2]; simp,
      Matrix.neg_apply, abs_neg]
    exact (matrix_linear_mem_lem_616 i j).trans (Nat.cast_le.2 (by omega))
  · convert matrix_linear_mem_lem_1776.pull (ArtinGaloisNs1956 s1) using 1
    simp only [← matrix_eq_lem_1666, ← witt_subspace_eq_lem_2272, artin_galois_mem_lem_16, linear_recurrence_eq_lem_688, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), ArtinGaloisNs1956 s2, Matrix.one_mul]
end PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
