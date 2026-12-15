import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm

namespace ProjectiveVarieties.E.ArtinGaloisNs122

theorem log_exp_le_lem_176 {L : Type} [Field L] {x : L} {H H' : ℝ} (l : H ≤ H') (h : PolynomialRingsNs10 H x) : PolynomialRingsNs10 H' x :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩

variable {d : ℕ} {K : Type} [Field K] [NumberField K]

theorem up (matrixLinearDef_486 : IsLogExpLePred10) {r M u : ℕ} {Δ : ℝ} (c : ℕ) (r1 : 1 ≤ r) (M0 : 0 < M) (D1 : 1 ≤ Δ) (du : d ≤ u) :
    Real.exp ((2 * r) ^ c * (1 + Real.log (M * d.factorial : ℕ) + Real.log Δ)) ≤ IsMvpolyPolyCardExistsPred10 ((c + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) r (M * Δ) := by
  have WittSubspaceWeightNs10 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 M0
  have d1 : (1 : ℝ) ≤ d.factorial := Nat.one_le_cast.2 d.factorial_pos
  have H0 : (1 : ℝ) ≤ M * Δ := one_le_mul_of_one_le_of_one_le WittSubspaceWeightNs10 D1
  rw [Nat.cast_mul, add_assoc, ← Real.log_mul (by positivity) (by positivity), mul_right_comm, mul_comm (M * Δ)]
  generalize (M : ℝ) * Δ = H at H0
  have s1 : d.factorial * H ≤ IsMvpolyPolyCardExistsPred10 (u.factorial + 0 + 1) r H := by
    have a := (matrixLinearDef_486 0 0 _ 0 u.factorial H H r1 H0).2.1
    exact (mul_le_mul ((Nat.cast_le.2 (Nat.factorial_le du)).trans a) (matrixLinearDef_486 0 0 _ 0 0 H H r1 H0).1 (by linarith) ((Nat.cast_nonneg _).trans a)).trans
      (matrixLinearDef_486 u.factorial 0 _ 0 0 H H r1 H0).2.2.2.1
  have h_diff_on_diff_hyp_44 := one_le_mul_of_one_le_of_one_le d1 H0
  exact (matrixLinearDef_486 c 0 _ 0 0 _ H r1 h_diff_on_diff_hyp_44).2.2.2.2.2.2.2.1.trans (((matrixLinearDef_486 (c + 1) _ _ _ 0 _ _ r1 h_diff_on_diff_hyp_44).2.2.1 le_rfl le_rfl s1).trans
    ((matrixLinearDef_486 (c + 1) (u.factorial + 0 + 1) _ _ 1 H H r1 H0).2.2.2.2.2.2.1 (one_mul _).ge).1)

theorem log_height_finrank_log_le_lem_8 (sh : LogHeightFinrankLogStruct) {x : K} {S : ℝ} (h : PolynomialRingsNs10 S x) : Height.logHeight₁ x ≤ 3 * (finrank ℚ K * Real.log S) := by
  obtain ⟨⟨t, t0, coeffSumDef_6, i⟩, h⟩ := h
  have S1 : 1 ≤ S := (Nat.one_le_cast.2 t0).trans coeffSumDef_6
  have a1 := (sh K (t * x)).2.1 (S * S) (one_le_mul_of_one_le_of_one_le S1 S1) ⟨i, fun ι => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul coeffSumDef_6 (h ι) (norm_nonneg _) (by linarith)⟩
  have a2 := (sh K t).2.1 S S1 ⟨by exact_mod_cast isIntegral_algebraMap (R := ℤ) (A := K) (x := t), fun ι => by rwa [map_natCast, Complex.norm_natCast]⟩
  have a3 := Height.logHeight₁_mul_le (t : K)⁻¹ (t * x)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 t0.ne'), Height.logHeight₁_inv] at a3
  rw [Real.log_mul (by positivity) (by positivity)] at a1
  linarith

theorem abelian_heights_le_lem_14 {h S L L' t A J q Q w c c' : ℝ} (h1 : h ≤ c * L + S / (w + A * J * Q + A + 1)) (h2 : S ≤ A * (L' + J * t)) (convexMeasureDef_642 : 0 ≤ L') (l : L' ≤ L) (t0 : 0 ≤ t) (PolynomialRingsNs498 : 0 ≤ A)
    (ConvexMeasureNs1902 : 0 ≤ J) (polynomial_rings_lt_lem_158 : 0 ≤ w) (q0 : 0 < q) (h_le_hyp_13644 : q ≤ Q) (cc : c + 1 ≤ c') : h ≤ c' * L + t / q := by
  have CoreArithmeticNs3418 : 0 < Q := q0.trans_le h_le_hyp_13644
  have p : 0 ≤ A * J * Q := by positivity
  have a1 : t / Q ≤ t / q := div_le_div_of_nonneg_left t0 q0 h_le_hyp_13644
  have a0 : 0 ≤ t / Q := by positivity
  have a2 : S / (w + A * J * Q + A + 1) ≤ L' + t / Q := by
    rw [div_le_iff₀ (by positivity)]
    have : A * (J * t) = t / Q * (A * J * Q) := by field_simp
    nlinarith [mul_nonneg convexMeasureDef_642 p, mul_nonneg convexMeasureDef_642 polynomial_rings_lt_lem_158, mul_nonneg a0 polynomial_rings_lt_lem_158, mul_nonneg a0 PolynomialRingsNs498]
  nlinarith

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (sh : LogHeightFinrankLogStruct) {σ : Type} (F : MvPolynomial σ K) : ∃ H : ℝ, 1 ≤ H ∧ ∀ α, PolynomialRingsNs10 H (F.coeff α) := by
  have p : 0 ≤ ∑ α ∈ F.support, Real.exp (Height.logHeight₁ (F.coeff α)) := by positivity
  refine ⟨∑ α ∈ F.support, Real.exp (Height.logHeight₁ (F.coeff α)) + 1, by linarith, fun α => log_exp_le_lem_176 ?_ (sh K _).1⟩
  by_cases m : α ∈ F.support
  · linarith [Finset.single_le_sum (f := fun α => Real.exp (Height.logHeight₁ (F.coeff α))) (fun _ _ => (Real.exp_pos _).le) m]
  · rw [notMem_support_iff.1 m, Height.logHeight₁_zero, Real.exp_zero]
    linarith

theorem fin {r u T m J c M : ℕ} {H H' Δ B h : ℝ} {hy : Fin T → ℝ} (r1 : 1 ≤ r) (finrank_exists_lem_34 : r ≤ u) (IsCoreArithmeticEqPred1610 : T ≤ u) (H0 : 1 ≤ H) (H1 : 1 ≤ H') (D1 : 1 ≤ Δ) (matrix_eq_zero_lem_168 : H ≤ H' ^ J)
    (IsMatrixSumEqPred2 : ∀ i, hy i ≤ 3 * (r * Real.log (IsMvpolyPolyCardExistsPred10 T r (H * Δ)))) (U : Real.exp ((2 * r) ^ (c + 1) * (1 + Real.log M + Real.log Δ)) ≤ B)
    (ht : h ≤ c * (1 + Real.log M + Real.log Δ) + (∑ i, hy i) / ((u + u * (3 * (u * (2 * u) ^ u)) * J * (2 * u) ^ m + u * (3 * (u * (2 * u) ^ u)) : ℕ) + 1)) :
    Real.exp h ≤ B * Real.exp (Real.log H' / ((2 * r) ^ m : ℕ)) := by
  have t0 := Real.log_nonneg H1
  have convexMeasureDef_642 := Real.log_nonneg D1
  have matrix_linear_le_lem_2338 : ∑ i, hy i ≤ (u * (3 * (u * (2 * u) ^ u)) : ℕ) * (1 + Real.log Δ + J * Real.log H') := by
    have a1 : Real.log (2 * (H * Δ)) ≤ 1 + Real.log Δ + J * Real.log H' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), ← Real.log_pow]
      linarith [Real.log_le_log (by positivity) matrix_eq_zero_lem_168, Real.log_two_lt_d9]
    have a2 : 0 ≤ Real.log (2 * (H * Δ)) := Real.log_nonneg (by nlinarith)
    have a3 : (2 * r) ^ T ≤ (2 * u) ^ u := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) IsCoreArithmeticEqPred1610)
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => IsMatrixSumEqPred2 i).trans ?_
    rw [Finset.card_fin, nsmul_eq_mul, IsMvpolyPolyCardExistsPred10, Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul u, mul_assoc, mul_assoc, mul_assoc, Nat.cast_ofNat]
    gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right U (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at ht
  refine abelian_heights_le_lem_14 ht matrix_linear_le_lem_2338 (by linarith) (by linarith [Real.log_natCast_nonneg M]) t0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (Nat.cast_le.2 (Nat.pow_le_pow_left (by omega) _)) ?_
  exact_mod_cast (Nat.lt_pow_self (by omega)).le

theorem matrix_linear_exists_of_poly_lem {r m : ℕ} {B H' : ℝ} (r1 : 1 ≤ r) (H1 : 1 ≤ H') : IsMvpolyPolyCardExistsPred10 m r (B * Real.exp (Real.log H' / ((2 * r) ^ m : ℕ))) = IsMvpolyPolyCardExistsPred10 m r B * H' ∧
    1 ≤ Real.exp (Real.log H' / ((2 * r) ^ m : ℕ)) := by
  have t0 := Real.log_nonneg H1
  refine ⟨?_, Real.one_le_exp (by positivity)⟩
  rw [IsMvpolyPolyCardExistsPred10, IsMvpolyPolyCardExistsPred10, ← mul_assoc, mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity), Real.exp_log (by positivity)]

end ProjectiveVarieties.E.ArtinGaloisNs122
