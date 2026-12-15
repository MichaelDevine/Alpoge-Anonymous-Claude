import Proofs.CoreArithmetic.LinearRecurrenceNs130CoreArithmeticEqPart10
import Proofs.MatrixLinear.LinearRecurrenceNs130NcardNeZero
import Proofs.CombinatoricsGraph.LinearRecurrenceNs130AbelianHeightsNs112

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

private theorem core_arithmetic_eq_lem_11444 {c c' : ℂ} {P Q : ℂ[X]} (hc : c ≠ 0) (hP : P.Monic) (hQ : Q.Monic)
    (h : C c * P = C c' * Q) : P = Q := by
  obtain rfl : c = c' := by simpa [hP.leadingCoeff, hQ.leadingCoeff] using congrArg leadingCoeff h
  exact mul_left_cancel₀ (C_ne_zero.2 hc) h

theorem core_arithmetic_eq_lem_17448 : IsArtinGaloisEqPred1718 := by
  intro cl convexMeasureDef_662 fl dl lt ld g k d hk hd
  obtain ⟨c, hc, hL⟩ := ld k (2 * g) hk
  refine ⟨c, hc, fun R _ C φ f hC hφ hf h_measurable_hyp_72 hfm => ?_⟩
  obtain ⟨χ, hχ, hq, hχ'⟩ := lt g k R C φ hC hk hφ h_measurable_hyp_72
  obtain ⟨e, he⟩ := core_arithmetic_eq_zero_lem_68 h_measurable_hyp_72 hfm
  obtain ⟨G, hG⟩ := ncard_ne_zero_of_sum_lem hk (fun a : Fin k => combinatorics_graph_le_lem_320 C (2 * g + a)) hq
  refine ⟨e, G /ₘ χ ^ (k + 2), fun ρ φ' f' h₁ h₂ => ?_⟩
  have hV := ((cl g R C hC).2.2.2.2 ℂ ρ).1
  have hA := convexMeasureDef_662.1 g _ hV
  have hφ' : CoreArithmeticEchelonNs2 k φ'.1 := h₁ ▸ h_measurable_hyp_72.map ρ
  have hf' : CoreArithmeticEchelonNs2 (k + 1) f'.1 := h₂ ▸ hfm.map ρ
  let h : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), combinatorics_graph_le_lem_320 _ _⟩
  obtain ⟨⟨b, hb⟩, ⟨c₀, hc₀, -⟩, -⟩ := fl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨⟨D, ⟨h_eq_hyp_8532, hD⟩, -⟩, h_step_hyp_7510, h_step_hyp_9926, -⟩ := dl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨M, hM⟩ := hb.matrix_exists_lem_84 h
  obtain ⟨IsPolyCoeffNatDegLePred6, c₁, -, diff_det_eq_of_matrix_lem_6⟩ := hχ' ρ φ' b M h₁ hb fun a => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, mvpoly_poly_exists_lem_72] using congrArg Subtype.val (hM a)
  obtain ⟨c₂, -, hb'⟩ := h_step_hyp_9926 D b hD hb
  obtain ⟨E, h_le_hyp_2016, hE, h_exp_le_hyp_114⟩ := hL _ g φ' f' h hA hφ' hf' fun a => combinatorics_graph_eq_lem_5658 cl hV (Nat.le_add_right _ _)
  have h_step_hyp_31388 := ncard_eventually_lem fl hA hk hφ' hf'
  have h_step_hyp_57550 := (hχ.map ρ).pow 2
  have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h_le_hyp_2940 : E = χ.map ρ ^ 2 * D := core_arithmetic_eq_lem_11444 (c' := c₁ ^ 2 * c₂) hc' h_le_hyp_2016 (h_step_hyp_57550.mul h_eq_hyp_8532) <|
    matrix_ncard_sum_ne_zero_lem <| h_step_hyp_31388.mono fun T hT => by
      rw [eval_mul, eval_C, ← h_exp_le_hyp_114 T hT, h_step_hyp_7510 b h M T hM, diff_det_eq_of_matrix_lem_6, hb' T hT]
      simp only [eval_mul, eval_C, eval_pow]
      ring
  have h_le_hyp_4568 : D.natDegree = d := by
    rw [h_le_hyp_2940, h_step_hyp_57550.natDegree_mul h_eq_hyp_8532, (hχ.map ρ).natDegree_pow, IsPolyCoeffNatDegLePred6] at hE
    omega
  have h_le_hyp_5934 : G.map ρ = χ.map ρ ^ (k + 2) * (Polynomial.C (c : ℂ) * D) := matrix_ncard_sum_ne_zero_lem <| by
    filter_upwards [h_step_hyp_31388, (E.finite_setOfPred_isRoot h_le_hyp_2016.ne_zero).compl_mem_cofinite] with T hT hT'
    rw [hG ρ _ φ' h h₁ (fun _ => rfl) T hT (by rw [h_exp_le_hyp_114 T hT]; exact mul_ne_zero hc' hT'), h_exp_le_hyp_114 T hT, h_le_hyp_2940]
    simp only [eval_mul, eval_C, eval_pow]
    ring
  obtain rfl := he ρ _ φ' f' c₀ h₁ h₂ hc₀
  refine ⟨(ρ ∘ e, fun i => D.coeff i), ⟨hφ', hf', hc₀, ?_⟩, rfl, ?_⟩
  · rwa [coeff_eq_of_nat_deg_lem_54 h_eq_hyp_8532 h_le_hyp_4568]
  · rw [coeff_eq_of_nat_deg_lem_54 h_eq_hyp_8532 h_le_hyp_4568, map_divByMonic _ (hχ.pow _), h_le_hyp_5934, Polynomial.map_pow,
      mul_divByMonic_cancel_left _ ((hχ.map ρ).pow _)]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
