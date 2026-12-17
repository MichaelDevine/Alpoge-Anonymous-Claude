import Proofs.Polynomial.PolyLaurentRingHomEqZero
import Proofs.Polynomial.PolyLaurentMatrixNeZero
import Proofs.Polynomial.PolyLaurentFilter2

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

private theorem eq_of_poly_complex_lem_8 {c c' : ℂ} {P Q : ℂ[X]} (hc : c ≠ 0) (hP : P.Monic) (hQ : Q.Monic)
    (h : C c * P = C c' * Q) : P = Q := by
  obtain rfl : c = c' := by simpa [hP.leadingCoeff, hQ.leadingCoeff] using congrArg leadingCoeff h
  exact mul_left_cancel₀ (C_ne_zero.2 hc) h

theorem aux_lem_22588 : auxDef_11069 := by
  intro cl aux_sym_8265 fl dl lt ld g k d hk hd
  obtain ⟨c, hc, hL⟩ := ld k (2 * g) hk
  refine ⟨c, hc, fun R _ C φ f hC hφ hf h_step_32964 hfm => ?_⟩
  obtain ⟨χ, hχ, hq, hχ'⟩ := lt g k R C φ hC hk hφ h_step_32964
  obtain ⟨e, he⟩ := laurent_ring_hom_eq_zero_lem h_step_32964 hfm
  obtain ⟨G, hG⟩ := poly_laurent_ne_zero_of_aeval_lem hk (fun a : Fin k => aux_mem_lem_286 C (2 * g + a)) hq
  refine ⟨e, G /ₘ χ ^ (k + 2), fun ρ φ' f' h₁ h₂ => ?_⟩
  have hV := ((cl g R C hC).2.2.2.2 ℂ ρ).1
  have hA := aux_sym_8265.1 g _ hV
  have hφ' : AuxNs2916 k φ'.1 := h₁ ▸ h_step_32964.map ρ
  have hf' : AuxNs2916 (k + 1) f'.1 := h₂ ▸ hfm.map ρ
  let h : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), aux_mem_lem_286 _ _⟩
  obtain ⟨⟨b, hb⟩, ⟨c₀, hc₀, -⟩, -⟩ := fl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨⟨D, ⟨h_step_48837, hD⟩, -⟩, h_step_6588, h_step_8739, -⟩ := dl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨M, hM⟩ := hb.matrix_lem_41 h
  obtain ⟨aux_sym_8921, c₁, -, aux_sym_6395⟩ := hχ' ρ φ' b M h₁ hb fun a => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, aeval_eq_lem_38] using congrArg Subtype.val (hM a)
  obtain ⟨c₂, -, hb'⟩ := h_step_8739 D b hD hb
  obtain ⟨E, h_step_7437, hE, h_step_42058⟩ := hL _ g φ' f' h hA hφ' hf' fun a => aux_lem_29748 cl hV (Nat.le_add_right _ _)
  have h_step_27684 := eventually_eq_lem_7 fl hA hk hφ' hf'
  have h_step_50931 := (hχ.map ρ).pow 2
  have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h_step_10826 : E = χ.map ρ ^ 2 * D := eq_of_poly_complex_lem_8 (c' := c₁ ^ 2 * c₂) hc' h_step_7437 (h_step_50931.mul h_step_48837) <|
    eq_of_poly_complex_lem_13 <| h_step_27684.mono fun T hT => by
      rw [eval_mul, eval_C, ← h_step_42058 T hT, h_step_6588 b h M T hM, aux_sym_6395, hb' T hT]
      simp only [eval_mul, eval_C, eval_pow]
      ring
  have h_step_16601 : D.natDegree = d := by
    rw [h_step_10826, h_step_50931.natDegree_mul h_step_48837, (hχ.map ρ).natDegree_pow, aux_sym_8921] at hE
    omega
  have h_step_21301 : G.map ρ = χ.map ρ ^ (k + 2) * (Polynomial.C (c : ℂ) * D) := eq_of_poly_complex_lem_13 <| by
    filter_upwards [h_step_27684, (E.finite_setOfPred_isRoot h_step_7437.ne_zero).compl_mem_cofinite] with T hT hT'
    rw [hG ρ _ φ' h h₁ (fun _ => rfl) T hT (by rw [h_step_42058 T hT]; exact mul_ne_zero hc' hT'), h_step_42058 T hT, h_step_10826]
    simp only [eval_mul, eval_C, eval_pow]
    ring
  obtain rfl := he ρ _ φ' f' c₀ h₁ h₂ hc₀
  refine ⟨(ρ ∘ e, fun i => D.coeff i), ⟨hφ', hf', hc₀, ?_⟩, rfl, ?_⟩
  · rwa [coeff_eq_of_poly_complex_lem_4 h_step_48837 h_step_16601]
  · rw [coeff_eq_of_poly_complex_lem_4 h_step_48837 h_step_16601, map_divByMonic _ (hχ.pow _), h_step_21301, Polynomial.map_pow,
      mul_divByMonic_cancel_left _ ((hχ.map ρ).pow _)]

end aux_sym_5167.aux_sym_7962.AuxNs5282
