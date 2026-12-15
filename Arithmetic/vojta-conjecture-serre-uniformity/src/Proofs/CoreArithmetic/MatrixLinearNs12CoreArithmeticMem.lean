module
public import Proofs.CoreArithmetic.MatrixLinearNs12PolySumZmod

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries AbcStatement Real UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace CoreArithmeticNs1586

private theorem core_arithmetic_mem_lem_48 (p : ℕ) :
    (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem coeff_eq_of_prime_sum_lem (hE : IsHasSumPrimeSumLePred) {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k)
    (a : Fin 2 → ZMod p) (g : ModularForm (Gamma p) k)
    (hg : ∀ τ, (2 * π * Complex.I) ^ k * g τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) (m : ℕ) :
    (qExpansion p g).coeff m = polySumZmodDef p k a m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have coeff_ne_zero_of_val_lem : (2 * π * Complex.I) ^ k ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  refine (ModularFormClass.qExpansion_coeff_unique hp (core_arithmetic_mem_lem_48 p) (fun τ => ?_) m).symm
  have hτ : g τ = ((2 * π * Complex.I) ^ k)⁻¹ * ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0 := by
    rw [← hg τ, inv_mul_cancel_left₀ coeff_ne_zero_of_val_lem]
  rw [hτ]
  simpa only [smul_eq_mul] using hE p k a τ hk

end CoreArithmeticNs1586

theorem core_arithmetic_eq_lem_18736 : CoreArithmeticNs1586 := by
  intro hF hE hG p k _ hk
  choose g hg using hF p k hk
  refine ⟨g, hg, fun σ t ht a m => ?_⟩
  rw [CoreArithmeticNs1586.coeff_eq_of_prime_sum_lem hE hk a (g a) (hg a) m,
    CoreArithmeticNs1586.coeff_eq_of_prime_sum_lem hE hk _ (g _) (hg _) m]
  exact hG p k σ t ht a m

end Arithmetic2.Variants.MatrixLinearNs12
