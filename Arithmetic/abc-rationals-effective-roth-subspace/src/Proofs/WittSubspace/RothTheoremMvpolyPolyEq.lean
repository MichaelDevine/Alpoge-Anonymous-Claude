import Proofs.MatrixLinear.RothTheoremMatrixLinearEq

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth
namespace WittSubspaceNs82
open Polynomial

theorem mvpoly_poly_eq_lem_644 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem matrix_linear_prop_lem_206 {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem nat_deg_ne_zero_of_mvpoly_poly_lem {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d
        (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) :=
          mvpoly_poly_eq_lem_644 _ F
  have h_step_hyp_33216 : Squarefree
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact matrix_linear_prop_lem_206 (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, mvpoly_poly_coeff_eq_lem_30 hF, coeff_eq_of_mvpoly_poly_lem_86 hF, MvPolynomial.map_C]
    rfl
  have IsPolyCoeffNatDegLePred6 :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk
        => by rw [coeff_map, coeff_eq_zero_of_mvpoly_poly_lem_44 hF hk, map_zero]
  have h_ne_zero_hyp_1492 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff
      d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have h_step_hyp_3190 :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm IsPolyCoeffNatDegLePred6 (le_natDegree_of_ne_zero h_ne_zero_hyp_1492)
  have h_mvpoly_poly_hyp_16 : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [deriv_nat_deg_eq_lem_14, h_step_hyp_3190]
  intro h0
  apply matrix_linear_ne_zero_of_prime_nat_deg_lem (fun h => h_ne_zero_hyp_1492 (by rw [h, coeff_zero]))
    (matrix_linear_not_of_deriv_prime_lem _ h_step_hyp_33216)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← h_mvpoly_poly_hyp_16, ← h_step_hyp_3190] at this
  exact this

theorem polynomial_rings_ne_zero_lem_408 (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) c ≠ 0 := by
  have : CharP (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p]
  exact hc

theorem mvpoly_poly_prop_lem_236 {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (IsPolyCoeffNatDegLePred6 : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0))
    (ha : ψ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have h_le_hyp_1350 : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [mvpoly_poly_eq_lem_644, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d
          (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have h_step_hyp_19510 : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have h_step_hyp_24324 : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, IsPolyCoeffNatDegLePred6 k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at h_le_hyp_1350 hres h_step_hyp_19510 h_step_hyp_24324
  have h_deriv_nat_deg_le_hyp_4 : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right h_step_hyp_24324 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) h_step_hyp_24324 h_deriv_nat_deg_le_hyp_4
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have h_step_hyp_61118 : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    have hx' := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
    rw [map_mul] at hx'
    rw [← h_le_hyp_1350]
    exact hx'
  obtain ⟨h, hh⟩ := h_step_hyp_61118
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q :=
      ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x
        * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C
      (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have core_arithmetic_eq_lem_23628 : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0)) := by
    rw [← h_step_hyp_19510]
    have h_eq_hyp_8490 : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q :=
        by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h_eq_hyp_8490 d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit core_arithmetic_eq_lem_23628 ((Ne.isUnit ha).map MvPolynomial.C)
  have h_dvd_hyp_98 : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have h_eq_hyp_32 := h_dvd_hyp_98.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using h_eq_hyp_32

theorem det_eq_lem_258 {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem mvpoly_poly_deriv_exists_lem_46 {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := weighted_homog_det_prop_of_mvpoly_poly_lem (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (weighted_homog_eq_of_mvpoly_poly_lem_8 m n hP (weighted_homog_deriv_eq_of_mvpoly_poly_lem hP))
  rw [← det_eq_lem_258] at hW
  exact mvpoly_poly_coeff_exists_lem_44 _ _ hW

theorem supp_coeff_le_of_mvpoly_poly_lem_18 (F : MvPolynomial (Fin 2) ℤ)
    (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ PolynomialRingsNs2010 F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold PolynomialRingsNs2010
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_of_coeff_lem_6 (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤
        B := by
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;>
    first | exact hf _ | exact hg _ | simpa using hB

theorem abs_le_of_coeff_lem_8 (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using abs_le_of_coeff_lem_6 f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

theorem abelian_heights_le_lem_230 {d N : ℕ} {A CoreArithmeticNs966 L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (h_le_hyp_11758 : A ≤ L)
    (val_fld_5610 : 1 ≤ CoreArithmeticNs966) (hC : CoreArithmeticNs966 ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * CoreArithmeticNs966) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have val_fld_5668 : 1 ≤ L := hA1.trans h_le_hyp_11758
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have log_le_fld_16 : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have h_log_abs_hyp_6 : 0 ≤ Real.log L := Real.log_nonneg val_fld_5668
  have h_log_le_hyp_836 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_le_hyp_1022 : 0 ≤ Real.log d := Real.log_nonneg core_arithmetic_eq_lem_3242
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos h_le_hyp_1950).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 h_le_hyp_1950.le)
  have h_lt_hyp_2276 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h_le_hyp_4022 : (0 : ℝ) < L := by linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by linarith
  have h_compact_hyp_6 : Real.log CoreArithmeticNs966 ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul h_lt_hyp_2276.ne' (by positivity), Real.log_pow, Real.log_mul core_arithmetic_exists_lem_828.ne' h_le_hyp_4022.ne'] at this
    exact this
  have h_coeff_nat_deg_eq_hyp : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) h_le_hyp_11758
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < CoreArithmeticNs966).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul log_le_fld_16 (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right log_le_fld_16 (by positivity)
  have has_deriv_eq_lem_62 : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have h_poly_hyp_102 : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have h_eq_hyp_7690 : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h_eq_hyp_7690 h_log_abs_hyp_6]

theorem norm_prod_le_lem {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d)
        (ha : polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    Arithmetic2.artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (PolynomialRingsNs2010 F)) := by
  have h_eq_hyp_998 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact mvpoly_poly_weighted_homog_eq_lem_10 hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d
      (d - 1) := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have h_le_hyp_4022 : 0 ≤ PolynomialRingsNs2010 F := by unfold PolynomialRingsNs2010; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ PolynomialRingsNs2010 F := by
    intro k
    obtain ⟨m, hm, -⟩ := mvpoly_poly_coeff_exists_lem_44 (P.coeff k) _ (h_eq_hyp_998 k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact supp_coeff_le_of_mvpoly_poly_lem_18 F _
  have core_arithmetic_eq_zero_lem_46 : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, coeff_eq_zero_of_mvpoly_poly_lem_44 hhom hk, map_zero]
  have h_abs_hyp_160 : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * PolynomialRingsNs2010 F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ PolynomialRingsNs2010 F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) h_le_hyp_4022
        _ = d * PolynomialRingsNs2010 F := mul_comm _ _
    · rw [core_arithmetic_eq_zero_lem_46 (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4022
  have hres := abs_le_of_coeff_lem_8 f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4022)
    (fun k => (hfB k).trans (le_mul_of_one_le_left h_le_hyp_4022 core_arithmetic_eq_lem_3242)) h_abs_hyp_160
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have h_le_hyp_11758 : |((polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 : ℤ) : ℝ)| ≤ PolynomialRingsNs2010 F := by rw [coeff_eq_of_mvpoly_poly_lem_86 hhom]; exact supp_coeff_le_of_mvpoly_poly_lem_18 F _
  have val_fld_5610 : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold Arithmetic2.artinGaloisDef
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 val_fld_5610)]
  exact abelian_heights_le_lem_230 hd (by omega) hA1 h_le_hyp_11758 val_fld_5610 hres

theorem mvpoly_poly_prop_lem_212 (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) F) := by
  refine mvpoly_poly_prop_lem_236 (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact coeff_eq_zero_of_mvpoly_poly_lem_44 hhom hk)
    (by rw [← hP, mvpoly_poly_coeff_eq_lem_30 hhom, coeff_eq_of_mvpoly_poly_lem_86 hhom]) (polynomial_rings_ne_zero_lem_408 p hpa) ?_
  intro h
  apply polynomial_rings_ne_zero_lem_408 p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end WittSubspaceNs82

open Polynomial WittSubspaceNs82 in
theorem witt_subspace_eq_lem_2244 : IsMvpolyPolyLogExistsPred8 := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have h_eq_hyp_998 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact mvpoly_poly_weighted_homog_eq_lem_10 hhom k
  have hr0 := WittSubspaceNs82.nat_deg_ne_zero_of_mvpoly_poly_lem hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, matrix_linear_eq_of_mvpoly_poly_lem_12, huniq⟩ := mvpoly_poly_deriv_exists_lem_46 h_eq_hyp_998 d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    norm_prod_le_lem hP hd hhom ha m0 matrix_linear_eq_of_mvpoly_poly_lem_12 hc, ?_⟩
  intro p _ h_nat_deg_hyp
  have hpa : ¬ (p : ℤ) ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 := fun h => h_nat_deg_hyp (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => h_nat_deg_hyp (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, mvpoly_poly_prop_lem_212 p hP hd hhom m0 hpa hpc⟩

end ExplicitBounds.RothTheorem

end
