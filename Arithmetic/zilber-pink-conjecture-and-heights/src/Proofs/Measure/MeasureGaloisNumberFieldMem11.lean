module
public import Proofs.Measure.MeasureGaloisNumberField317
public import Proofs.Measure.MeasureGaloisNumberFieldEq135

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs26
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}

theorem mem_of_alg_hom_lem_7 (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : aux_sym_1797) :
    T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
  ((T.aux_lem_20661 β N').choose_spec (aux_sym_271 Y 0 o) (aux_sym_271 Y 0 o) (aux_sym_271 (w.aux_sym_1597 Y N') 2 o)
    (aux_sym_271 (w.aux_sym_1597 Y N') 1 o)).mpr rfl

theorem eq_of_alg_hom_lem_242 (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : aux_sym_1797) :
    T.H * T.aux_sym_3093 β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hd := T.dvd _ (mem_of_alg_hom_lem_7 T β (N' := N') o)
  rw [show T.aux_sym_3093 β N' o = hd.choose from dif_pos hd]
  exact hd.choose_spec.symm

theorem eq_of_alg_hom_lem_206 (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ ω.S) (u : 𝓞 L) {o o' : aux_sym_1797}
    (h₁ : T.aux_sym_2277 β N' (false, u) o = T.aux_sym_2277 β N' (false, u) o')
    (h₂ : T.aux_sym_2277 β N' (true, u + T.u P) o = T.aux_sym_2277 β N' (true, u + T.u P) o') :
    aux_sym_9859 (w.finsetDef_213 Y N') o = aux_sym_9859 (w.finsetDef_213 Y N') o' := by
  change T.U β N' o + u * T.aux_sym_3093 β N' o = T.U β N' o' + u * T.aux_sym_3093 β N' o' at h₁
  change T.U' β N' o + (u + T.u P) * T.aux_sym_3093 β N' o = T.U' β N' o' + (u + T.u P) * T.aux_sym_3093 β N' o' at h₂
  have hH : T.H ≠ 0 := fun h => T.unit P hP (by rw [h, map_zero])
  have hπ : T.H + (T.m₀ : 𝓞 L) * T.u P ≠ 0 := fun h => T.aux_sym_9977 P hP (by rw [h, map_zero])
  have e₁ := eq_of_alg_hom_lem_242 T β (N' := N') o
  have e₂ := eq_of_alg_hom_lem_242 T β (N' := N') o'
  have key : (T.H + (T.m₀ : 𝓞 L) * T.u P) *
      ((T.U' β N' o - T.U β N' o) - (T.U' β N' o' - T.U β N' o')) = 0 := by
    linear_combination T.H * (h₂ - h₁) - T.u P * e₁ + T.u P * e₂
  have hD : T.U' β N' o - T.U β N' o = T.U' β N' o' - T.U β N' o' :=
    sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hπ)
  have hy : T.aux_sym_3093 β N' o = T.aux_sym_3093 β N' o' := mul_left_cancel₀ hH (by rw [e₁, e₂, hD])
  have ha : T.U β N' o = T.U β N' o' := by
    rw [hy] at h₁
    exact add_right_cancel h₁
  have hb : T.U' β N' o = T.U' β N' o' := by linear_combination hD + ha
  have hU : T.algHomDef_98 β N' o = T.algHomDef_98 β N' o' := w.aux_injective_lem_133 β ha
  have hU' : T.algHomDef_73 β N' o = T.algHomDef_73 β N' o' := w.aux_injective_lem_133 β hb
  exact T.aux_lem_31701 β hY hN o o' (by rw [aux_sym_352, hU, hU'])

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs26
