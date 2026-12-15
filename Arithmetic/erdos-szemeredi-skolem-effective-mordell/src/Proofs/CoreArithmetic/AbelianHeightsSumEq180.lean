module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsLt

@[expose] public section

namespace Arithmetic2.AbelianHeights

private lemma sum_eq_lem_180 {g : ℕ} (M k : ℕ) (c : CoreArithmeticNs3768 g M) :
    (∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M) =
      ((∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma norm_eq_lem_134 {g : ℕ} (M k : ℕ) (c : CoreArithmeticNs3768 g M) :
    ‖IsSumLtPred22 M k c‖ = 1 := by
  rw [IsSumLtPred22, sum_eq_lem_180]
  set r : ℝ := ∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma polynomial_rings_eq_lem_5366 {g M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M) :
    polynomialRingsDef_1190 hM 1 c = c := by
  refine Prod.ext rfl ?_
  funext j
  exact Fin.ext (by simp [polynomialRingsDef_1190, Nat.mod_eq_of_lt (c.2 j).isLt])

private lemma polynomial_rings_exists_lem_754 {g M : ℕ} (c : CoreArithmeticNs3768 g M) : IsSumLtPred22 M 1 c = 1 := by
  have h : ∀ j, ((c.2 j : ℕ) / M : ℕ) = 0 := fun j => Nat.div_eq_of_lt (c.2 j).isLt
  simp [IsSumLtPred22, h]

theorem core_arithmetic_eq_lem_6294 : IsNormLtPred2 :=
  fun _ _ hM k => ⟨norm_eq_lem_134 _ k, polynomial_rings_eq_lem_5366 hM, polynomial_rings_exists_lem_754⟩

end Arithmetic2.AbelianHeights
