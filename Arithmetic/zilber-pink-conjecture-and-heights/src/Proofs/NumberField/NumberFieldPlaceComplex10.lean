import Mathlib
import Proofs.NumberField.NumberFieldPlaceIdeal19
import Proofs.NumberField.NumberFieldPlaceFinrank81
import Proofs.NumberField.NumberFieldPlaceComplexNeZero3
import Proofs.NumberField.NumberFieldPlaceComplexEq7
import Proofs.NumberField.NumberFieldComplexDeriv3

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem aux_lem_5167 (hFE : numberFieldComplexDerivDef) (h : aux_sym_9833.numberFieldDef_166) : numberFieldComplexDerivDef_5 := by
  intro K _ _
  obtain ⟨W, h_step_2235, h_step_34266, h_step_19053⟩ := h K
  have h_step_38057 := complex_deriv_lem_155 hFE K
  have hA : ∀ w : ℂ, 1 / 2 < w.re → numberFieldComplexDef hFE K w ≠ 0 := by
    intro w hw
    have h_step_12015 : numberFieldComplexDef hFE K w = W w :=
      eq_of_complex_deriv_lem_14 (σ := 1 / 2) h_step_38057.differentiableOn h_step_2235
        (fun s hs => by rw [eq_of_complex_lem_628 hFE K hs, h_step_34266 s hs]) hw
    rw [h_step_12015]
    exact h_step_19053 w hw
  have hB : ∀ w : ℂ, 0 < w.re → (numberFieldComplexDef hFE K w = 0 ↔ aux_sym_193.aux_sym_7919 hFE K w = 0) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hw
      exact lt_irrefl _ hw
    rw [eq_of_complex_lem_165 hFE K hw0, div_eq_zero_iff, ← iff_of_complex_lem_43 hFE K hw]
    exact ⟨fun h' => h'.resolve_right hw0, fun h' => Or.inl h'⟩
  refine ⟨numberFieldComplexDef hFE K, h_step_38057, fun s hs => eq_of_complex_lem_628 hFE K hs, ?_⟩
  intro s hs hz
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hxi : aux_sym_193.aux_sym_7919 hFE K s = 0 := (hB s hs).1 hz
    have h_step_44406 : aux_sym_193.aux_sym_7919 hFE K (1 - s) = 0 := by
      rw [aux_sym_193.eq_of_complex_lem_531]
      exact hxi
    have aux_sym_8919 : (1 - s).re = 1 - s.re := by simp [Complex.sub_re, Complex.one_re]
    have h1 : 1 / 2 < (1 - s).re := by rw [aux_sym_8919]; linarith
    have h2 : 0 < (1 - s).re := by linarith
    exact hA (1 - s) h1 ((hB (1 - s) h2).2 h_step_44406)
  · exact heq
  · exact absurd hz (hA s hgt)

end aux_sym_956

end AuxNs288
