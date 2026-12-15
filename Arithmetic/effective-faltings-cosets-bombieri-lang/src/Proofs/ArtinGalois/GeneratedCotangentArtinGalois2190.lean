module
public import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisStruct652

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem artin_galois_prop_lem_2190
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_coeff_ne_hyp : z o = 1)
    (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_hyp_7622 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
    (hψ : ∀ f, (ψ f : ArtinGaloisStruct652 F d) = algebraMap _ (ArtinGaloisStruct652 F d) (Φ f))
    (G : MvPolynomial (Fin (r + 1)) (AlgebraicClosure F))
    (hG : aeval (fun l => ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩) G = 0) :
    eval (fun l => algebraMap F (AlgebraicClosure F) (z l) /
      algebraMap F (AlgebraicClosure F) (z o)) G = 0 := by
  set E := AlgebraicClosure F
  set A := MvPowerSeries (Fin d) E
  set M := ArtinGaloisStruct652 F d
  have h1 : aeval (fun l => algebraMap A M (Φ (w (wittSubspaceDef_1026 l)))) G = 0 := by
    have h := congrArg (IntermediateField.val (artinGaloisDef_1238 Φ w wittSubspaceDef_1026)) hG
    rw [map_zero, comp_aeval_apply] at h
    simpa only [IntermediateField.coe_val, hψ] using h
  have h2 : aeval (fun l => Φ (w (wittSubspaceDef_1026 l))) G = 0 := by
    apply IsFractionRing.injective A M
    rw [map_zero, ← h1]
    exact comp_aeval_apply _ (IsScalarTower.toAlgHom E A M) G
  have h3 := congrArg (MvPowerSeries.constantCoeff (σ := Fin d) (R := E)) h2
  rw [map_aeval, map_zero] at h3
  have hc : (MvPowerSeries.constantCoeff (σ := Fin d) (R := E)).comp (algebraMap E A) =
      RingHom.id E := by
    ext a
    simp [A, MvPowerSeries.algebraMap_apply]
  rw [hc] at h3
  simp only [coe_eval₂Hom, h_step_hyp_7622, hw0, hxc] at h3
  simp only [h_coeff_ne_hyp, map_one, div_one]
  exact h3

end Corollaries.GeneratedCotangent
