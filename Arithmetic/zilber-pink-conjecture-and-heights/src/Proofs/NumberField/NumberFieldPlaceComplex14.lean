import Mathlib
import Proofs.NumberField.NumberFieldPlaceIdeal19
import Proofs.NumberField.NumberFieldPlaceComplexEq4
import Proofs.NumberField.NumberFieldPlaceIdealMem5
import Proofs.NumberField.NumberFieldPlaceComplexEq7

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem aux_lem_4495 (h : numberFieldComplexDerivDef_5) : complexDef_12 := by
  intro N _ χ s hs0 hs1 aux_sym_6647
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {N} ℚ K
  have hN : N ≠ 0 := NeZero.ne N
  obtain ⟨Z, h_step_38057, h_step_1431, h_step_48431⟩ := h K
  have hs : s ≠ 1 := by
    intro h1
    rw [h1] at hs1
    simp at hs1
  have hF : DifferentiableOn ℂ (fun t ↦ Z t * aux_sym_8698 N K t) {(1 : ℂ)}ᶜ :=
    (h_step_38057.mul (complex_deriv_lem_137 (K := K) hN)).differentiableOn
  have hG : DifferentiableOn ℂ
      (fun t ↦ (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t) {(1 : ℂ)}ᶜ := by
    intro t ht
    have ht' : t ≠ 1 := ht
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul (differentiableAt_id.sub_const 1)
    have := DifferentiableAt.fun_finsetProd (u := Finset.univ)
      (f := fun (χ' : DirichletCharacter ℂ N) t ↦ χ'.LFunction t) (x := t)
      (fun χ' _ ↦ DirichletCharacter.differentiableAt_LFunction χ' t (Or.inl ht'))
    simpa using this
  have h_step_12015 : ∀ t : ℂ, 1 < t.re →
      Z t * aux_sym_8698 N K t = (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t := by
    intro t ht
    rw [h_step_1431 t ht, mul_assoc, complex_prod_eq_lem_3 (N := N) (K := K) ht]
  have key := eq_of_complex_deriv_lem_30 hF hG h_step_12015 (s := s) hs
  have aux_sym_8200 : ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction s = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ χ) aux_sym_6647
  simp only [aux_sym_8200, mul_zero] at key
  rcases mul_eq_zero.mp key with aux_sym_5944 | hB
  · exact h_step_48431 s hs0 aux_sym_5944
  · exact absurd hB (ne_zero_of_complex_lem_13 (K := K) hN hs0)

end aux_sym_956

end AuxNs288
