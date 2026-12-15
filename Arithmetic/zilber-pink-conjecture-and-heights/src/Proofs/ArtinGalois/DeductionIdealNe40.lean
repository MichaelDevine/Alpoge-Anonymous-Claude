import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem ideal_ne_lem_40 (ψ : Gal(M/K) →* ℂˣ) : idealIdealDef_26 K M ψ ⊤ = 1 := by
  unfold idealIdealDef_26
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero,
    Multiset.prod_zero]

theorem artin_galois_eq_of_ideal_lem_72 (ψ : Gal(M/K) →* ℂˣ) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (matrix_eq_zero_lem_168 : J ≠ ⊥) :
    idealIdealDef_26 K M ψ (I * J) = idealIdealDef_26 K M ψ I * idealIdealDef_26 K M ψ J := by
  unfold idealIdealDef_26
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by simpa using hI) (by simpa using matrix_eq_zero_lem_168),
    Multiset.map_add, Multiset.prod_add]

theorem artin_galois_eq_of_ideal_lem_70 (ψ : Gal(M/K) →* ℂˣ) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hp0 : p ≠ ⊥) : idealIdealDef_26 K M ψ p = ψ (convexMeasureDef_12 K M p) := by
  unfold idealIdealDef_26
  have hirr : Irreducible p := (Ideal.prime_of_isPrime hp0 hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]

theorem norm_eq_of_ideal_lem_2 (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ‖idealIdealDef_26 K M ψ I‖ = 1 := by
  have hg : ∀ g : Gal(M/K), ‖(ψ g : ℂ)‖ = 1 := by
    intro g
    have deriv_coeff_nat_deg_le_lem_6 : (ψ g : ℂ) ^ Nat.card Gal(M/K) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6 Nat.card_pos.ne'
  unfold idealIdealDef_26
  induction UniqueFactorizationMonoid.normalizedFactors I using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, hg, mul_one]

end

end ArtinGaloisNs1706

end Deduction
