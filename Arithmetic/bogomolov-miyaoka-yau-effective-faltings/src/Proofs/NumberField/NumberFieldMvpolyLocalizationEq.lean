module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField MvPolynomial

theorem alg_hom_aeval_eq_of_number_field_lem {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : AuxNs455 k r)
    {σ F : Type} [Field F] [Algebra k F]
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (p : MvPolynomial (Fin (r + 1)) k) :
    e (aeval Z.ξ p) = algebraMap _ _ (aeval u p) := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [h_step_36913]
  exact MvPolynomial.aeval_algebraMap_apply (FractionRing (MvPowerSeries σ F)) u p

theorem mvpoly_alg_hom_of_number_field_lem {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : AuxNs455 k r)
    {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) {σ F : Type} [Field F]
    [Algebra k F] (e : Z.K →ₐ[k] FractionRing (MvPowerSeries σ F))
    (u : Fin (r + 1) → MvPowerSeries σ F) (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (u l))
    (ν : Fin Z.n → σ)
    (h_step_3931 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries σ F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y)) (a : Fin ω.g) (s : Fin Z.n) :
    e (Z.aux_sym_198 ω a (Z.D s)) =
      algebraMap _ _ (∑ l, aeval u (ω.c a Z.o l) * MvPowerSeries.pderiv (ν s) (u l)) := by
  simp only [AuxNs455.aux_sym_198, map_sum, map_mul, alg_hom_aeval_eq_of_number_field_lem Z e u h_step_36913, h_step_3931 s _ _ (h_step_36913 _)]

end AuxNs3019.AuxNs4389.AuxNs5524
