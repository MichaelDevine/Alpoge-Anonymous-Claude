module
public import Proofs.MatrixLinear.PolynomialRingsNs1740Sized2
public import Proofs.PolynomialRings.PolynomialRingsNs1850MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1740
open MvPolynomial Arithmetic2.V.EffectiveForm

variable {ι T F : Type} [Fintype ι] [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {PolynomialRingsNs1498 : T → ι → MvPolynomial ι ℤ}

omit [Fintype ι] in
theorem deriv_prop_lem_54 {derivDef_20 : ℕ} (hD : ∀ t l, Bounded2 derivDef_20 (PolynomialRingsNs1498 t l))
    (h_le_hyp_2874 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (PolynomialRingsNs1498 t l)) (t : T) (l : ι) :
    Sized2 w J 1 derivDef_20 (MvPowerSeries.pderiv t (w l)) :=
  ⟨PolynomialRingsNs1498 t l, hD t l, by rw [pow_one, mul_comm]; exact h_le_hyp_2874 t l⟩

theorem Sized2.mvpoly_poly_eq_of_computable_lem {m N b complexAnalyticDef_86 derivDef_20 : ℕ} (hcard : Fintype.card ι ≤ m) (matrix_eq_zero_lem_168 : Bounded2 complexAnalyticDef_86 J)
    (hD : ∀ t l, Bounded2 derivDef_20 (PolynomialRingsNs1498 t l))
    (h_le_hyp_2874 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (PolynomialRingsNs1498 t l))
    {f : MvPowerSeries T F} (h : Sized2 w J N b f) (t : T) :
    Sized2 w J (N + 2) (N + 2 * b + 2 * complexAnalyticDef_86 + derivDef_20 + m + 1) (MvPowerSeries.pderiv t f) := by
  obtain ⟨A, hA, hfA⟩ := h
  set D := MvPowerSeries.pderiv (R := F) t
  set j := aeval w J
  have hchain : ∀ P : MvPolynomial ι ℤ,
      j * D (aeval w P) = aeval w (∑ l, MvPolynomial.pderiv l P * PolynomialRingsNs1498 t l) := by
    intro P
    rw [PolynomialRingsNs1850.mvpoly_poly_eq_of_supp_lem, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← h_le_hyp_2874 t l]
    ring
  have deriv_coeff_nat_deg_le_lem_6 : ((N : MvPowerSeries T F) * j ^ (N - 1)) * j = N * j ^ N := by
    rcases N with _ | N
    · simp
    · simp [pow_succ, mul_assoc]
  have hquot : D f * j ^ (N + 2) = j * (j * D (aeval w A)) - N * aeval w A * (j * D j) := by
    have hD := congrArg D hfA
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul] at hD
    rw [← hD, ← hfA]
    linear_combination (-(f * j * D j)) * deriv_coeff_nat_deg_le_lem_6
  refine ⟨J * ∑ l, MvPolynomial.pderiv l A * PolynomialRingsNs1498 t l -
    C (N : ℤ) * A * ∑ l, MvPolynomial.pderiv l J * PolynomialRingsNs1498 t l, ?_, ?_⟩
  · have hsum : ∀ {g : ℕ} (P : MvPolynomial ι ℤ), Bounded2 g P →
        Bounded2 (2 * g + derivDef_20 + m) (∑ l, MvPolynomial.pderiv l P * PolynomialRingsNs1498 t l) := fun P hP =>
      Bounded2.mono (by rw [Finset.card_univ]; omega)
        (Bounded2.core_arithmetic_prop_lem_8 Finset.univ _ fun l _ =>
          Bounded2.mul (Bounded2.mvpoly_poly_eq_of_computable_lem l hP) (hD t l))
    have hN : Bounded2 N (C (N : ℤ) : MvPolynomial ι ℤ) :=
      mvpoly_poly_tot_deg_le_lem_60 _ (by simpa using Nat.lt_two_pow_self.le)
    exact Bounded2.core_arithmetic_prop_lem_12
      (Bounded2.mono (by omega) (Bounded2.mul matrix_eq_zero_lem_168 (hsum A hA)))
      (Bounded2.mono (by omega)
        (Bounded2.mul (Bounded2.mul hN hA) (hsum J matrix_eq_zero_lem_168)))
  · rw [hquot, map_sub, map_mul, map_mul, map_mul, ← hchain, ← hchain, aeval_C]
    simp [j]

end Corollaries.GeneratedCotangent.PolynomialRingsNs1740
