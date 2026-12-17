import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem eq_of_complex_lem_1106 (ψ : Gal(M/K) →* ℂˣ) : idealComplexProdDef_2 K M ψ ⊤ = 1 := by
  unfold idealComplexProdDef_2
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero,
    Multiset.prod_zero]

theorem eq_of_ideal_complex_lem_7 (ψ : Gal(M/K) →* ℂˣ) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (aux_sym_5952 : J ≠ ⊥) :
    idealComplexProdDef_2 K M ψ (I * J) = idealComplexProdDef_2 K M ψ I * idealComplexProdDef_2 K M ψ J := by
  unfold idealComplexProdDef_2
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by simpa using hI) (by simpa using aux_sym_5952),
    Multiset.map_add, Multiset.prod_add]

theorem eq_of_ideal_complex_lem_6 (ψ : Gal(M/K) →* ℂˣ) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hp0 : p ≠ ⊥) : idealComplexProdDef_2 K M ψ p = ψ (aux_decl_111 K M p) := by
  unfold idealComplexProdDef_2
  have hirr : Irreducible p := (Ideal.prime_of_isPrime hp0 hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]

theorem norm_eq_of_ideal_complex_lem (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ‖idealComplexProdDef_2 K M ψ I‖ = 1 := by
  have hg : ∀ g : Gal(M/K), ‖(ψ g : ℂ)‖ = 1 := by
    intro g
    have aux_sym_5406 : (ψ g : ℂ) ^ Nat.card Gal(M/K) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one aux_sym_5406 Nat.card_pos.ne'
  unfold idealComplexProdDef_2
  induction UniqueFactorizationMonoid.normalizedFactors I using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, hg, mul_one]

end

end AuxNs3766

end AuxNs288
