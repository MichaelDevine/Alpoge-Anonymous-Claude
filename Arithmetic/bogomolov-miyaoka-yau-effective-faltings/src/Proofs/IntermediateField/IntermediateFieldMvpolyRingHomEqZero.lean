module
public import Proofs.IntermediateField.IntermediateFieldLocalizationAlgHom

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open MvPolynomial

variable {ι F : Type} [Field F] {T : Finset ι} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem alg_hom_eval_eq_zero_of_mvpoly_lem_2
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (aux_sym_10735 : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_step_49849 : z o = 1)
    (hxc : ∀ l, x (aux_sym_10735 l) = z l)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_6692 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
    (hψ : ∀ f, (ψ f : localizationDef_14 F d) = algebraMap _ (localizationDef_14 F d) (Φ f))
    (G : MvPolynomial (Fin (r + 1)) (AlgebraicClosure F))
    (hG : aeval (fun l => ψ ⟨w (aux_sym_10735 l), aux_lem_30403 (aux_sym_10735 l)⟩) G = 0) :
    eval (fun l => algebraMap F (AlgebraicClosure F) (z l) /
      algebraMap F (AlgebraicClosure F) (z o)) G = 0 := by
  set E := AlgebraicClosure F
  set A := MvPowerSeries (Fin d) E
  set M := localizationDef_14 F d
  have h1 : aeval (fun l => algebraMap A M (Φ (w (aux_sym_10735 l)))) G = 0 := by
    have h := congrArg (IntermediateField.val (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)) hG
    rw [map_zero, comp_aeval_apply] at h
    simpa only [IntermediateField.coe_val, hψ] using h
  have h2 : aeval (fun l => Φ (w (aux_sym_10735 l))) G = 0 := by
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
  simp only [coe_eval₂Hom, h_step_6692, hw0, hxc] at h3
  simp only [h_step_49849, map_one, div_one]
  exact h3

end AuxNs3019.AuxNs4389
