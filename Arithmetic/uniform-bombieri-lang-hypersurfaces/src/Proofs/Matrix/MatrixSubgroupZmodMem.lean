module
public import Proofs.Polynomial.PolyMatrixRingHom6

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 aux_sym_4157 Real UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace AuxNs2753

private theorem subgroup_mem_lem (p : ℕ) :
    (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem coeff_eq_of_zmod_prime_lem (hE : zmodPrimeComplexDef_8) {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k)
    (a : Fin 2 → ZMod p) (g : ModularForm (Gamma p) k)
    (hg : ∀ τ, (2 * π * Complex.I) ^ k * g τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) (m : ℕ) :
    (qExpansion p g).coeff m = polyZmodPrimeDef p k a m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have aux_sym_8036 : (2 * π * Complex.I) ^ k ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  refine (ModularFormClass.qExpansion_coeff_unique hp (subgroup_mem_lem p) (fun τ => ?_) m).symm
  have hτ : g τ = ((2 * π * Complex.I) ^ k)⁻¹ * ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0 := by
    rw [← hg τ, inv_mul_cancel_left₀ aux_sym_8036]
  rw [hτ]
  simpa only [smul_eq_mul] using hE p k a τ hk

end AuxNs2753

theorem aux_lem_24336 : AuxNs2753 := by
  intro hF hE hG p k _ hk
  choose g hg using hF p k hk
  refine ⟨g, hg, fun σ t ht a m => ?_⟩
  rw [AuxNs2753.coeff_eq_of_zmod_prime_lem hE hk a (g a) (hg a) m,
    AuxNs2753.coeff_eq_of_zmod_prime_lem hE hk _ (g _) (hg _) m]
  exact hG p k σ t ht a m

end aux_sym_5167.AuxNs105.aux_sym_66
