import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1202

open Arithmetic2.MilnorWood.PolynomialRingsNs482

variable {R : Type} [CommRing R]

private lemma polynomial_rings_eq_of_coeff_lem_4 {x : R⸨X⸩} (hx : ∀ n < 0, x.coeff n = 0) :
    ∃ p : PowerSeries R, HahnSeries.ofPowerSeries ℤ R p = x := by
  refine ⟨PowerSeries.mk fun n => x.coeff n, ?_⟩
  ext i
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · exact (hx i h).symm
  · rw [PowerSeries.coeff_mk]
    congr 1
    omega

private lemma poly_deriv_eq_of_mvpoly_lem_34 (Q : MvPolynomial (Fin 3) R) :
    Polynomial.derivative (aeval (![0, 1, Polynomial.X] : Fin 3 → Polynomial R) Q) =
      aeval (![0, 1, Polynomial.X] : Fin 3 → Polynomial R) (pderiv 2 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, hp, Derivation.leibniz, pderiv_X, smul_eq_mul]
    fin_cases i <;> simp
    ring

theorem ideal_exists_lem_106 {δ : ℕ} {G : PolynomialRingsNs232 R} {X : Fin 3 → R⸨X⸩} (hP : IsCoeffExistsPred28 δ G X) {M : ℕ}
    (hM : 1 ≤ M) :
    ∃ e ∈ (aeval (R := R) X).range, (∃ u ∈ (aeval (R := R) X).range, 1 - e = X 2 ^ M * u) ∧
      (∃ w ∈ (aeval (R := R) X).range, X 2 ^ M * e = X 0 ^ M * w) ∧
      ∃ t ∈ (aeval (R := R) X).range, e * X 2 = X 0 * t := by
  obtain ⟨-, -, -, h_step_hyp_61424, hX1, ρ, hGX, h_step_hyp_40776, hρ, -, h_step_hyp_10702⟩ := hP
  have hP' : ∀ i, ∃ p : PowerSeries R, HahnSeries.ofPowerSeries ℤ R p = X i :=
    fun i => polynomial_rings_eq_of_coeff_lem_4 (h_step_hyp_40776 i).2
  choose P hP using hP'
  obtain ⟨h_step_hyp_1510, h_step_hyp_1722⟩ := polynomial_rings_eq_of_coeff_lem_4 hρ
  let ι : PowerSeries R →ₐ[R] R⸨X⸩ :=
    { HahnSeries.ofPowerSeries ℤ R with
      commutes' := fun _ => rfl }
  have hι : ∀ p, ι p = HahnSeries.ofPowerSeries ℤ R p := fun p => rfl
  have h_step_hyp_2220 : ∀ Q : MvPolynomial (Fin 3) R, ι (aeval P Q) = aeval X Q := by
    intro Q
    rw [comp_aeval_apply]
    simp only [hι, hP]
  have hκ : ∀ Q : MvPolynomial (Fin 3) R,
      PowerSeries.constantCoeff (aeval P Q) = eval ![0, 1, 0] Q := by
    intro Q
    rw [map_aeval]
    have h1 : (PowerSeries.constantCoeff (R := R)).comp (algebraMap R (PowerSeries R)) = RingHom.id R := by
      ext r; simp
    have h2 : (fun i => PowerSeries.constantCoeff (P i)) = ![0, 1, 0] := by
      funext i
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← (h_step_hyp_40776 i).1, ← hP i,
        ← LaurentSeries.coeff_coe_powerSeries]
      rfl
    rw [h1, h2]
    rfl
  have h_ne_zero_hyp_1506 : eval ![0, 1, 0] G = 0 := by
    rw [← hκ]
    have : aeval P G = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [← hι, h_step_hyp_2220, hGX, map_zero]
    rw [this, map_zero]
  have hunit : IsUnit (eval ![0, 1, 0] (pderiv 2 G)) := by
    rw [← hκ]
    have h3 := congrFun h_step_hyp_10702 2
    simp only [cross_apply, h_step_hyp_61424, hX1, LaurentSeries.derivative_apply, Pi.smul_apply, smul_eq_mul, deriv_sum_eq_lem_42,
      Matrix.cons_val] at h3
    have core_arithmetic_eq_lem_3242 : LaurentSeries.hasseDeriv R 1 (1 : R⸨X⸩) = 0 := by
      rw [← HahnSeries.single_zero_one (Γ := ℤ) (R := R), LaurentSeries.hasseDeriv_single]; simp
    have hds : LaurentSeries.hasseDeriv R 1 (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
      rw [LaurentSeries.hasseDeriv_single]; simp
    rw [core_arithmetic_eq_lem_3242, hds] at h3
    have h4 : h_step_hyp_1510 * aeval P (pderiv 2 G) = -1 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [map_mul, ← hι (aeval P _), h_step_hyp_2220, h_step_hyp_1722, map_neg, map_one]
      simpa using h3.symm
    refine (isUnit_iff_exists_inv.mpr ⟨-h_step_hyp_1510, ?_⟩).map _
    rw [mul_neg, mul_comm, h4, neg_neg]
  set v : Fin 3 → Polynomial R := ![0, 1, Polynomial.X] with core_arithmetic_eq_lem_15176
  set p := aeval v G with hp
  have h_step_hyp_13654 : ∀ Q : MvPolynomial (Fin 3) R, (aeval v Q).eval 0 = eval ![0, 1, 0] Q := by
    intro Q
    have h_eq_hyp_9734 : (fun i => Polynomial.aeval (0 : R) (v i)) = ![0, 1, 0] := by
      funext i
      fin_cases i <;> simp [v]
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, h_eq_hyp_9734]
    rfl
  have hp0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hp, h_step_hyp_13654, h_ne_zero_hyp_1506]
  have hp1 : IsUnit (p.coeff 1) := by
    have : p.coeff 1 = (Polynomial.derivative p).coeff 0 := by
      rw [Polynomial.coeff_derivative]; simp
    rw [this, Polynomial.coeff_zero_eq_eval_zero, hp, poly_deriv_eq_of_mvpoly_lem_34, h_step_hyp_13654]
    exact hunit
  set p₁ := Polynomial.divX p with hp₁
  have hpp : p = p₁ * Polynomial.X := by
    have := Polynomial.divX_mul_X_add p
    rw [hp0, map_zero, add_zero] at this
    exact this.symm
  obtain ⟨c, hc⟩ := hp1
  have hcop : IsCoprime (Polynomial.X : Polynomial R) p₁ := by
    have hq := Polynomial.divX_mul_X_add p₁
    rw [hp₁, Polynomial.coeff_divX, zero_add, ← hc] at hq
    refine ⟨-(Polynomial.C (↑c⁻¹ : R) * Polynomial.divX p₁), Polynomial.C (↑c⁻¹ : R), ?_⟩
    rw [← hp₁] at hq
    have h_step_hyp_31332 : Polynomial.C (↑c⁻¹ : R) * Polynomial.C (↑c : R) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    linear_combination (-(Polynomial.C (↑c⁻¹ : R))) * hq + h_step_hyp_31332
  obtain ⟨A, B, hAB⟩ := hcop.pow (m := M) (n := M)
  set v' : Fin 3 → PolynomialRingsNs232 R := ![0, MvPolynomial.X 1, MvPolynomial.X 2] with hv'
  obtain ⟨g, hg⟩ : (MvPolynomial.X 0 : PolynomialRingsNs232 R) ∣ G - aeval v' G := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    conv_lhs => rw [← aeval_X_left_apply G]
    rw [← Ideal.Quotient.mkₐ_eq_mk R, comp_aeval_apply, comp_aeval_apply]
    have h_eq_hyp_9734 : (fun i => Ideal.Quotient.mkₐ R (Ideal.span {(MvPolynomial.X 0 : PolynomialRingsNs232 R)})
        (MvPolynomial.X i)) = fun i => Ideal.Quotient.mkₐ R (Ideal.span {(MvPolynomial.X 0 : PolynomialRingsNs232 R)}) (v' i) := by
      funext i
      fin_cases i
      · rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
        simp [v']
      · rfl
      · rfl
    rw [h_eq_hyp_9734]
  let ψ : Polynomial R →ₐ[R] R⸨X⸩ := (aeval X).comp (Polynomial.aeval (MvPolynomial.X 2))
  have h_mem_hyp_822 : ∀ q, ψ q ∈ (aeval (R := R) X).range := fun q => AlgHom.mem_range_self _ _
  have h_step_hyp_46422 : ψ Polynomial.X = X 2 := by
    show aeval X (Polynomial.aeval (MvPolynomial.X 2) Polynomial.X) = X 2
    rw [Polynomial.aeval_X, aeval_X]
  have h_norm_hyp : ψ p = -(X 0 * aeval X g) := by
    have h5 : ψ p = aeval X (aeval v' G) := by
      have hf1 : (fun i => ψ (v i)) = ![0, 1, X 2] := by
        funext i
        fin_cases i
        · exact map_zero ψ
        · exact map_one ψ
        · exact h_step_hyp_46422
      have hf2 : (fun i => aeval X (v' i)) = ![0, 1, X 2] := by
        funext i
        fin_cases i
        · exact map_zero _
        · exact (aeval_X X 1).trans hX1
        · exact aeval_X X 2
      rw [hp, comp_aeval_apply, comp_aeval_apply, hf1, hf2]
    have core_arithmetic_eq_lem_23628 := congrArg (aeval X) hg
    rw [map_sub, hGX, map_mul, aeval_X] at core_arithmetic_eq_lem_23628
    rw [h5]
    linear_combination -core_arithmetic_eq_lem_23628
  have hgmem : aeval X g ∈ (aeval (R := R) X).range := AlgHom.mem_range_self _ _
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  refine ⟨ψ (B * p₁ ^ (m + 1)), h_mem_hyp_822 _, ⟨ψ A, h_mem_hyp_822 _, ?_⟩, ⟨ψ B * (-aeval X g) ^ (m + 1),
    Subalgebra.mul_mem _ (h_mem_hyp_822 _) (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ hgmem) _), ?_⟩,
    ⟨-(ψ (B * p₁ ^ m) * aeval X g), Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (h_mem_hyp_822 _) hgmem), ?_⟩⟩
  · have := congrArg ψ hAB
    rw [map_add, map_mul, map_mul, map_pow, h_step_hyp_46422, map_one] at this
    rw [← this, map_mul]
    ring
  · have : X 2 ^ (m + 1) * ψ (B * p₁ ^ (m + 1)) = ψ B * ψ p ^ (m + 1) := by
      simp only [hpp, map_mul, map_pow, h_step_hyp_46422]; ring
    rw [this, h_norm_hyp]
    ring
  · have : ψ (B * p₁ ^ (m + 1)) * X 2 = ψ (B * p₁ ^ m) * ψ p := by
      simp only [hpp, map_mul, map_pow, h_step_hyp_46422]; ring
    rw [this, h_norm_hyp]
    ring

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs8.PolynomialRingsNs1202
