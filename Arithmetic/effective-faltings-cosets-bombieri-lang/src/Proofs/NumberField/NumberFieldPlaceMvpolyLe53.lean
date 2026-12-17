module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.NumberField.NumberFieldPlaceMvpolyIff
public import Proofs.NumberField.NumberFieldMvpolyFinrank88

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4794
open NumberField

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem place_ideal_le_of_number_field_lem (ω : AuxNs3590 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (h_step_49849 : z o ≠ 0) :
    ∃ V : Finset (FinitePlace F), ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) ≤ ω.aux_sym_2182 z ∧
      ∀ u ∉ V, numberFieldPlaceFinsetDef_3 ω.Λ u fun l => z l / z o := by
  obtain ⟨T, hT, hs⟩ := AuxNs5908.aux_lem_15662 ω z ho h_step_49849 1 one_pos
  refine ⟨T, ?_, fun u hu => (hT u hu).2⟩
  simpa using hs

theorem le_of_number_field_lem_72 (ω : AuxNs3590 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    0 ≤ ω.aux_sym_2182 z := by
  exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem log_le_lem_338 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end AuxNs3019.AuxNs3294.AuxNs4794
