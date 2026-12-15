module
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisStruct652

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {T : Finset ι}
  {mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] [DecidableEq ι] in
theorem artin_galois_eq_lem_6824 (wittSubspaceDef_1026 : Fin (r + 1) → ι) (o : Fin (r + 1)) (hwo : w (wittSubspaceDef_1026 o) = 1)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026) :
    ψ ⟨w (wittSubspaceDef_1026 o), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 o)⟩ = 1 := by
  rw [show (⟨w (wittSubspaceDef_1026 o), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 o)⟩ : polynomialRingsDef_1004 x w) = 1 from
    Subtype.ext hwo, map_one]

omit [Fintype ι] [DecidableEq ι] in
theorem artin_galois_eq_lem_5648 (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
    (hψ : ∀ f, (ψ f : ArtinGaloisStruct652 F d) = algebraMap _ (ArtinGaloisStruct652 F d) (Φ f)) :
    IntermediateField.adjoin (AlgebraicClosure F)
      (Set.range fun l => ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩) = ⊤ := by
  have hcomp : (Subtype.val ∘ fun l => ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩) =
      fun l =>
        algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (ArtinGaloisStruct652 F d) (Φ (w (wittSubspaceDef_1026 l))) :=
    funext fun l => hψ _
  apply IntermediateField.lift_injective (artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp, hcomp]

omit [Fintype ι] [DecidableEq ι] in
theorem artin_galois_eq_zero_lem_778 (wittSubspaceDef_1026 : Fin (r + 1) → ι)
    (h_weighted_homog_hyp : ∀ i, aeval (fun l => w (wittSubspaceDef_1026 l)) (ρ i) = 0)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026) (i : h_step_hyp_20042) :
    aeval (fun l => ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ρ i)) = 0 := by
  let p : Fin (r + 1) → polynomialRingsDef_1004 x w := fun l => ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩
  have zmodDef_48 : aeval p (ρ i) = 0 := by
    apply Subtype.ext
    have core_arithmetic_eq_lem_15176 := MvPolynomial.comp_aeval_apply (R := k) p
      ((polynomialRingsDef_1004 x w).val.restrictScalars k) (ρ i)
    simp only [AlgHom.restrictScalars_apply, Subalgebra.coe_val] at core_arithmetic_eq_lem_15176
    rw [core_arithmetic_eq_lem_15176]
    exact h_weighted_homog_hyp i
  rw [MvPolynomial.aeval_map_algebraMap]
  have : IsScalarTower k F (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026),
      IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026),
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F)]
  have h_coeff_eq_hyp_12 := MvPolynomial.comp_aeval_apply (R := k) p (ψ.restrictScalars k) (ρ i)
  simp only [zmodDef_48, map_zero] at h_coeff_eq_hyp_12
  exact h_coeff_eq_hyp_12.symm

end Corollaries.GeneratedCotangent
