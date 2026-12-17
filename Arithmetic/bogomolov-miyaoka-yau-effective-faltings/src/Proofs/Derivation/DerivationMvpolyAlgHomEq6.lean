module
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebra4
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomMem2
public import Proofs.Derivation.DerivationKaehlerLinearMapEq4

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {aux_sym_6104 : ι → MvPolynomial ι ℤ} {x : ι → F} {w : ι → MvPowerSeries T F} {r d : ℕ}

theorem derivation_mvpoly_eq_of_alg_hom_lem (hx : aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T aux_sym_6104 x)
    (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (aux_sym_10735 : Fin (r + 1) → ι) (h_step_24890 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, AuxNs1037 x w (h_step_24890 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_20037 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_step_24890 j t * MvPowerSeries.pderiv t f))
    (ψ : subalgebraDef_28 x w →ₐ[F] intermediateFieldAlgHomDef_20 Φ w aux_sym_10735)
    (hψ : ∀ f, (ψ f : localizationDef_14 F d) = algebraMap _ (localizationDef_14 F d) (Φ f)) :
    ∃ Θ : Fin d → Derivation (AlgebraicClosure F) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735) (intermediateFieldAlgHomDef_20 Φ w aux_sym_10735), ∀ j f,
      Θ j (ψ f) = ψ ⟨∑ t, h_step_24890 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
        sum_lem_79 (hcU j) fun t =>
          (aux_iff_lem_1189.mp f.2).aux_decl_121 hx hw0 h_step_41654 hw t⟩ := by
  classical
  choose D hD using fun j : Fin d =>
    derivation_localization_eq_lem (MvPowerSeries.pderiv (R := AlgebraicClosure F) j)
  have hgen : ∀ j (f : subalgebraDef_28 x w),
      D j (algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (localizationDef_14 F d) (Φ f)) =
        (ψ ⟨∑ t, h_step_24890 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          sum_lem_79 (hcU j) fun t =>
            (aux_iff_lem_1189.mp f.2).aux_decl_121 hx hw0 h_step_41654 hw t⟩ : localizationDef_14 F d) := by
    intro j f
    rw [hD, h_step_20037, hψ]
  have hS : ∀ j, ∀ s ∈ Set.range fun l => algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F))
      (localizationDef_14 F d) (Φ (w (aux_sym_10735 l))), D j s ∈ intermediateFieldAlgHomDef_20 Φ w aux_sym_10735 := by
    rintro j _ ⟨l, rfl⟩
    rw [hgen j ⟨w (aux_sym_10735 l), aux_lem_30403 _⟩]
    exact (ψ _).2
  choose Θ hΘ using fun j => intermediate_field_derivation_eq_lem (D j) (hS j)
  refine ⟨Θ, fun j f => Subtype.ext ?_⟩
  rw [hΘ, hψ]
  exact hgen j f

end AuxNs3019.AuxNs4389
