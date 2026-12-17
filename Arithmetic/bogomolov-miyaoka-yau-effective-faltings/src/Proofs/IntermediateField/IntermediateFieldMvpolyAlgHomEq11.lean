module
public import Proofs.IntermediateField.IntermediateFieldLocalizationAlgHom

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open MvPolynomial

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {T : Finset ι}
  {aux_sym_6104 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}

omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_alg_hom_lem_195 (aux_sym_10735 : Fin (r + 1) → ι) (o : Fin (r + 1)) (hwo : w (aux_sym_10735 o) = 1)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) :
    ψ ⟨w (aux_sym_10735 o), aux_lem_30403 (aux_sym_10735 o)⟩ = 1 := by
  rw [show (⟨w (aux_sym_10735 o), aux_lem_30403 (aux_sym_10735 o)⟩ : subalgebraDef_28 x w) = 1 from
    Subtype.ext hwo, map_one]

omit [Fintype ι] [DecidableEq ι] in
theorem intermediate_field_eq_of_alg_hom_lem_2 (aux_sym_10735 : Fin (r + 1) → ι)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
    (hψ : ∀ f, (ψ f : localizationDef_14 F d) = algebraMap _ (localizationDef_14 F d) (Φ f)) :
    IntermediateField.adjoin (AlgebraicClosure F)
      (Set.range fun l => ψ ⟨w (aux_sym_10735 l), aux_lem_30403 (aux_sym_10735 l)⟩) = ⊤ := by
  have hcomp : (Subtype.val ∘ fun l => ψ ⟨w (aux_sym_10735 l), aux_lem_30403 (aux_sym_10735 l)⟩) =
      fun l =>
        algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (localizationDef_14 F d) (Φ (w (aux_sym_10735 l))) :=
    funext fun l => hψ _
  apply IntermediateField.lift_injective (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp, hcomp]

omit [Fintype ι] [DecidableEq ι] in
theorem alg_hom_aeval_eq_zero_lem_2 (aux_sym_10735 : Fin (r + 1) → ι)
    (h_step_779 : ∀ i, aeval (fun l => w (aux_sym_10735 l)) (ρ i) = 0)
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) (i : h_step_17734) :
    aeval (fun l => ψ ⟨w (aux_sym_10735 l), aux_lem_30403 (aux_sym_10735 l)⟩)
      (map (algebraMap k (AlgebraicClosure F)) (ρ i)) = 0 := by
  let p : Fin (r + 1) → subalgebraDef_28 x w := fun l => ⟨w (aux_sym_10735 l), aux_lem_30403 (aux_sym_10735 l)⟩
  have aux_sym_1515 : aeval p (ρ i) = 0 := by
    apply Subtype.ext
    have aux_sym_6589 := MvPolynomial.comp_aeval_apply (R := k) p
      ((subalgebraDef_28 x w).val.restrictScalars k) (ρ i)
    simp only [AlgHom.restrictScalars_apply, Subalgebra.coe_val] at aux_sym_6589
    rw [aux_sym_6589]
    exact h_step_779 i
  rw [MvPolynomial.aeval_map_algebraMap]
  have : IsScalarTower k F (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735),
      IsScalarTower.algebraMap_apply F (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735),
      IsScalarTower.algebraMap_apply k F (AlgebraicClosure F)]
  have h_step_8296 := MvPolynomial.comp_aeval_apply (R := k) p (ψ.restrictScalars k) (ρ i)
  simp only [aux_sym_1515, map_zero] at h_step_8296
  exact h_step_8296.symm

end AuxNs3019.AuxNs4389
