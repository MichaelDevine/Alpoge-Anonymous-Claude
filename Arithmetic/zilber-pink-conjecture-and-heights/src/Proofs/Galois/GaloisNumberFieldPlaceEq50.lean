import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Complex.SubgroupComplexFinsetEq3
import Proofs.Galois.GaloisNumberFieldPlaceNe4

namespace AuxNs288
namespace AuxNs4586

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem card_eq_of_number_field_complex_lem {K : Type} [Field K] [NumberField K] (c : aux_sym_851 K) (s : ℂ) :
    c.aux_sym_146 s = Gammaℝ s ^ (nrRealPlaces K - c.aux_sym_4017.card + nrComplexPlaces K) *
      Gammaℝ (s + 1) ^ (c.aux_sym_4017.card + nrComplexPlaces K) := by
  unfold aux_sym_851.aux_sym_146
  rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
  ring

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem complex_prod_mem_lem (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a) (s : ℂ) :
    ∏ ψ ∈ aux_decl_572 K L, (aux_sym_857 hr ψ).aux_sym_146 s =
      Gammaℝ s ^ nrRealPlaces L * Gammaℂ s ^ nrComplexPlaces L := by
  simp_rw [card_eq_of_number_field_complex_lem]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, ← mul_assoc, ← pow_add]
  have hcard : (aux_decl_572 K L).card = Nat.card Gal(L/K) := complex_card_eq_lem_4 hab
  have hS := card_sum_mem_lem hr hab
  have hle : ∀ ψ ∈ aux_decl_572 K L, (aux_sym_857 hr ψ).aux_sym_4017.card ≤ nrRealPlaces K := fun ψ _ => by
    classical
    convert Finset.card_le_univ (aux_sym_857 hr ψ).aux_sym_4017
  have hfin : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have aux_sym_8921 : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have h_step_50758 : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hK := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hL := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have h2 : ∑ ψ ∈ aux_decl_572 K L, ((aux_sym_857 hr ψ).aux_sym_4017.card + nrComplexPlaces K) =
      nrComplexPlaces L := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, hS]
  have h_step_48525 : ∑ ψ ∈ aux_decl_572 K L, ((nrRealPlaces K - (aux_sym_857 hr ψ).aux_sym_4017.card +
      nrComplexPlaces K) + (aux_sym_857 hr ψ).aux_sym_4017.card) =
      Nat.card Gal(L/K) * (nrRealPlaces K + nrComplexPlaces K) := by
    rw [Finset.sum_congr rfl (g := fun _ => nrRealPlaces K + nrComplexPlaces K)
      (fun ψ hψ => by have := hle ψ hψ; omega), Finset.sum_const, smul_eq_mul, hcard]
  rw [Finset.sum_add_distrib] at h_step_48525
  have h1 : ∑ ψ ∈ aux_decl_572 K L, (nrRealPlaces K - (aux_sym_857 hr ψ).aux_sym_4017.card +
      nrComplexPlaces K) = nrRealPlaces L + nrComplexPlaces L := by
    rw [← h_step_50758] at aux_sym_8921
    rw [← hK, ← hL] at aux_sym_8921
    generalize ∑ ψ ∈ aux_decl_572 K L, (nrRealPlaces K - (aux_sym_857 hr ψ).aux_sym_4017.card +
      nrComplexPlaces K) = X at h_step_48525 ⊢
    generalize ∑ ψ ∈ aux_decl_572 K L, (aux_sym_857 hr ψ).aux_sym_4017.card = S at h_step_48525 hS
    generalize Nat.card Gal(L/K) = n at h_step_48525 hS aux_sym_8921
    generalize nrRealPlaces L = a at aux_sym_8921 ⊢
    generalize nrComplexPlaces L = b at aux_sym_8921 hS ⊢
    generalize nrRealPlaces K = c at aux_sym_8921 h_step_48525
    generalize nrComplexPlaces K = d at aux_sym_8921 h_step_48525 hS
    have e1 : (c + 2 * d) * n = n * c + 2 * (n * d) := by ring
    have e2 : n * (c + d) = n * c + n * d := by ring
    rw [e1] at aux_sym_8921
    rw [e2] at h_step_48525
    generalize n * c = aux_sym_6833 at aux_sym_8921 h_step_48525
    generalize n * d = nd at aux_sym_8921 h_step_48525 hS
    omega
  rw [h1, h2]

end

end AuxNs4586
end AuxNs288
