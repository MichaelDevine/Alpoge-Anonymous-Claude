import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceComplex6

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem of_number_field_lem_55 (h_step_37933 : numberFieldComplexDerivDef_5) {K : Type} [Field K] [NumberField K]
    {c : aux_sym_851 K} {M : Type} [Field M] [NumberField M] (h : numberFieldComplexDerivDef_2 c M) : c.auxDef_2049 := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, h_step_39519, aux_sym_8526⟩ := h
  obtain ⟨Z, h_step_38057, h_step_1431, h_step_46335⟩ := h_step_37933 M
  refine ⟨f, hf, hfeq, ?_⟩
  intro s hs aux_sym_6822
  have hF : Differentiable ℂ (fun t => f t * g t - E t * Z t) :=
    (hf.mul hg).sub (hE.mul h_step_38057)
  have hFa : AnalyticOnNhd ℂ (fun t => f t * g t - E t * Z t) Set.univ :=
    fun z _ => hF.analyticAt z
  have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {t : ℂ | 1 < t.re} := by norm_num
  have aux_sym_398 : (fun t => f t * g t - E t * Z t) =ᶠ[nhds (2 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds h2] with t ht
    have ht' : 1 < t.re := ht
    simp only [Pi.zero_apply]
    rw [h_step_1431 t ht', aux_sym_8526 t ht', sub_self]
  have aux_sym_6647 := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) aux_sym_398 (Set.mem_univ s)
  simp only [Pi.zero_apply, aux_sym_6822, zero_mul, zero_sub, neg_eq_zero] at aux_sym_6647
  have h_step_44884 : Z s = 0 := (mul_eq_zero.mp aux_sym_6647).resolve_left (h_step_39519 s hs)
  exact h_step_46335 s hs h_step_44884

end

end AuxNs288.AuxNs3937
