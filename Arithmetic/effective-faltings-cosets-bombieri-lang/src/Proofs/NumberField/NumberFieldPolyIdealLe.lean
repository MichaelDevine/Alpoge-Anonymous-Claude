module
public import Proofs.NumberField.NumberFieldMvpolyPoly77

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial NumberField IsDedekindDomain

namespace AuxNs2570

variable {F : Type} [Field F] [NumberField F]

theorem ideal_log_le_lem_6 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  have h : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem aux_le_lem_4167 (g : (𝓞 F)[X]) (x : F) : 0 ≤ finrankIdealLogDef_5 g x :=
  div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ideal_log_le_lem_6 v) (Nat.cast_nonneg _)

theorem aux_le_lem_3448 : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  unfold aux_sym_5167.aux_sym_349.aux_sym_7133
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact add_nonneg zero_le_one (Real.log_nonneg h)

theorem aux_lem_25788 (x : F) : ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

end AuxNs2570

theorem aux_lem_9154 : AuxNs2570 := fun _ _ _ =>
  ⟨AuxNs2570.aux_le_lem_4167, AuxNs2570.aux_le_lem_3448, AuxNs2570.aux_lem_25788⟩

end aux_sym_5167.AuxNs6011
