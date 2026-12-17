import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13

namespace AuxNs288

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace aux_sym_851

variable {K : Type*} [Field K] [NumberField K]

private lemma ideal_coeff_eq_lem (c : aux_sym_851 K) (n : ℕ) :
    c.coeff n = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I := by
  unfold aux_sym_851.coeff
  exact finsum_mem_eq_finite_toFinset_sum _ _

private lemma aux_lem_335 (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset.card :=
  Nat.card_eq_card_finite_toFinset _

theorem ideal_card_eq_lem_3 (n : ℕ) :
    (aux_sym_62 K).coeff n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [ideal_coeff_eq_lem, aux_lem_335]
  simp [aux_sym_851.aux_sym_62]

theorem aux_sym_7032 (s : ℂ) : (aux_sym_62 K).complexCoeffDef s = dedekindZeta K s := by
  simp only [aux_sym_851.complexCoeffDef, dedekindZeta]
  congr 1
  funext n
  exact ideal_card_eq_lem_3 n

theorem complex_eq_lem_204 (s : ℂ) :
    (aux_sym_62 K).aux_sym_146 s = Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
  simp [aux_sym_851.aux_sym_146, aux_sym_851.aux_sym_62]

theorem aux_lem_25098 : (aux_sym_62 K).aux_sym_72 := fun _ _ _ => rfl

theorem norm_le_lem_12 (c : aux_sym_851 K) (n : ℕ) :
    ‖c.coeff n‖ ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [ideal_coeff_eq_lem, aux_lem_335]
  calc ‖∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I‖
      ≤ ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, ‖c.toFun I‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun I _ => c.norm_le_one I
    _ = _ := by simp

theorem aux_eq_lem_186 (c : aux_sym_851 K) : c.coeff 1 = 1 := by
  have hs : {I : Ideal (𝓞 K) | Ideal.absNorm I = 1} = {⊤} :=
    Set.ext fun _ => Ideal.absNorm_eq_one_iff
  show ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = 1}, c.toFun I = 1
  rw [hs, finsum_mem_singleton, c.map_top]

end aux_sym_851

end AuxNs288
