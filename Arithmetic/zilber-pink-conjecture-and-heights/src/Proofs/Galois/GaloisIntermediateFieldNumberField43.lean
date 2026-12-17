import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs428

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (E : IntermediateField K L) [IsGalois K E]

omit [NumberField K] [NumberField L] [IsGalois K L] in
private theorem alg_hom_lem_36 (σ : Gal(L/K)) (x : 𝓞 E) :
    algebraMap (𝓞 E) (𝓞 L) (AlgEquiv.restrictNormalHom E σ • x) =
      σ • algebraMap (𝓞 E) (𝓞 L) x := by
  apply RingOfIntegers.coe_injective
  have h1 : ∀ y : 𝓞 E, algebraMap (𝓞 L) L (algebraMap (𝓞 E) (𝓞 L) y) =
      algebraMap E L (algebraMap (𝓞 E) E y) := fun y => rfl
  have h2 : ∀ (g : Gal(L/K)) (y : 𝓞 L), algebraMap (𝓞 L) L (g • y) =
      g (algebraMap (𝓞 L) L y) := fun g y => rfl
  have h3 : ∀ (g : Gal(E/K)) (y : 𝓞 E), algebraMap (𝓞 E) E (g • y) =
      g (algebraMap (𝓞 E) E y) := fun g y => rfl
  rw [h1, h2, h1, h3]
  exact AlgEquiv.restrictNormal_commutes σ E _

theorem alg_hom_of_ideal_lem_6 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} (h : IsArithFrobAt (𝓞 K) σ Q) :
    IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom E σ) (Q.under (𝓞 E)) := by
  intro x
  rw [Ideal.under_under, Ideal.under, Ideal.mem_comap, map_sub, map_pow]
  have hx := h (algebraMap (𝓞 E) (𝓞 L) x)
  rw [MulSemiringAction.toAlgHom_apply] at hx ⊢
  rw [alg_hom_lem_36 E σ x]
  exact hx

theorem alg_hom_mem_of_ideal_lem_4 {σ : Gal(L/K)} {Q : Ideal (𝓞 L)} (h : σ ∈ Q.inertia Gal(L/K)) :
    AlgEquiv.restrictNormalHom E σ ∈ (Q.under (𝓞 E)).inertia Gal(↥E/K) := by
  rw [Ideal.mem_inertia] at h ⊢
  intro x
  rw [Ideal.under, Ideal.mem_comap, map_sub, alg_hom_lem_36 E σ x]
  exact h _

end

end AuxNs428

end AuxNs3766

end AuxNs288
