import Proofs.ArtinGalois.FieldArtinGaloisIffPart3

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field
open Genus Genus.PolynomialRingsNs50

theorem artin_galois_eq_of_surj_lem_14 (c : ConvexMeasureNs20) (ge : CoreArithmeticNs184) {O F κ : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field F] [PerfectField F] [Algebra O F] [IsFractionRing O F] [Field κ] [PerfectField κ]
    {g : ℕ} (τ : O →+* κ) (hτ : Function.Surjective τ) (C : CoreArithmeticNs2430 O g) (hC : C.CoreArithmeticModelNs)
    (hF : IsIntegrallyClosed (C.map (algebraMap O F)).ring) (hκ : IsIntegrallyClosed (C.map τ).ring) :
    C.CoreArithmeticNs946 fun _ : Unit => 1 := by
  intro L _ _ ρ
  have key : ∀ (k : Type) [Field k] [PerfectField k] (σ : O →+* k) (ρ' : k →+* L), (∀ a, ρ' (σ a) = ρ a) →
      IsIntegrallyClosed (C.map σ).ring → IsIntegrallyClosed (C.map ρ).ring := fun k _ _ σ ρ' h hk => by
    obtain rfl : ρ'.comp σ = ρ := RingHom.ext h
    exact (ge k g _ ((c.core_arithmetic_eq_lem_24118.val_fld_5560 O g C hC).2.2.2.2.2.1 k σ).1 hk L ρ').1 ⟨(), by simp⟩
  refine iff_of_true ⟨(), by simp⟩ ?_
  by_cases h : RingHom.ker ρ = ⊥
  · have hi := (RingHom.injective_iff_ker_eq_bot ρ).2 h
    exact key F _ (IsFractionRing.lift hi) (IsFractionRing.lift_algebraMap hi) hF
  · have e : RingHom.ker τ ≤ RingHom.ker ρ := (IsLocalRing.ker_eq_maximalIdeal τ hτ).trans_le
      (IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime ρ).isMaximal h)).ge
    exact key κ τ (τ.liftOfSurjective hτ ⟨ρ, e⟩) (RingHom.liftOfRightInverse_comp_apply _ _ _ _) hκ

end Arithmetic2.MilnorWood.Field
