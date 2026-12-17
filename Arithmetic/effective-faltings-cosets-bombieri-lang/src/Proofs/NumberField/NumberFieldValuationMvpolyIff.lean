module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField IsDedekindDomain

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem AuxNs3590.aux_iff_lem_1359 (ω : AuxNs3590 ρ) {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) {c : E}
    (hc : c ≠ 0) : ω.AuxNs5216 (c • z) ↔ ω.AuxNs5216 z := by
  have aux_sym_8036 : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have h_step_28292 : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold AuxNs3590.AuxNs5216
  simp_rw [aux_sym_8036, h_step_28292]

theorem AuxNs3590.eq_of_number_field_lem_22 (ω : AuxNs3590 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {c : F} (hc : c ≠ 0) : ω.aux_sym_2182 (c • z) = ω.aux_sym_2182 z := by
  have hlt : ∀ (v : HeightOneSpectrum (𝓞 F)) (a b : F),
      v.valuation F (c * a) < v.valuation F (c * b) ↔ v.valuation F a < v.valuation F b := by
    intro v a b
    have aux_sym_6589 : 0 < v.valuation F c := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
    rw [map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left aux_sym_6589
  unfold AuxNs3590.aux_sym_2182
  simp only [Pi.smul_apply, smul_eq_mul, hlt]

end AuxNs3019.AuxNs3294
