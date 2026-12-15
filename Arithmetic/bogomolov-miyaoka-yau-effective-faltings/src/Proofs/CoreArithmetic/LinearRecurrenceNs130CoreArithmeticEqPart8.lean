import Proofs.MatrixLinear.LinearRecurrenceNs130CoreArithmeticExists
import Proofs.LinearRecurrence.LinearRecurrenceNs130LinearRecurrenceEq
import Proofs.CombinatoricsGraph.LinearRecurrenceNs130AbelianHeightsNs112

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_eq_lem_11970 : IsArtinGaloisEqPred1380 := by
  intro hC hG hF hD h_step_hyp_31524 h_step_hyp_43882 g k d hk
  obtain ⟨c₀, hc₀, h_step_hyp_43882⟩ := h_step_hyp_43882 k (2 * g) hk
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (c₀ : ℂ) two_pos
  refine ⟨c, fun h => hc₀ (by rw [h, zero_pow two_ne_zero] at hc; exact_mod_cast hc.symm), ?_⟩
  intro R _ C φ f h hV hφ hf hm _ hh
  obtain ⟨χ, I, hχ, hI⟩ := core_arithmetic_exists_lem_418 h_step_hyp_31524 hV hk hφ hm
  refine ⟨I h, I fun i => f ^ (i : ℕ), fun a i => I (Function.update (fun i => f ^ (i : ℕ)) i (h a)), ?_⟩
  intro ρ φ' f' h' u hφ' hf' hh' hu T hT
  have hV' := ((hC g R C hV).2.2.2.2 ℂ ρ).1
  have hA := hG.1 g _ hV'
  obtain ⟨⟨b, hb⟩, -⟩ := hF _ g k φ' f' hA hk hu.1 hu.2.1
  let e : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), combinatorics_graph_le_lem_320 _ _⟩
  obtain ⟨M, hM⟩ := hb.matrix_exists_lem_84 e
  obtain ⟨N, hN⟩ := hb.matrix_exists_lem_84 h'
  obtain ⟨N', hN'⟩ := hb.matrix_exists_lem_84 fun i => f' ^ (i : ℕ)
  obtain ⟨c', hc', diff_det_eq_of_matrix_lem_6, hI⟩ := hI ρ φ' b e M hφ' hb (fun _ => rfl) hM
  obtain ⟨D, hD', -, hg⟩ := h_step_hyp_43882 _ g φ' f' e hA hu.1 hu.2.1 fun a => combinatorics_graph_eq_lem_5658 hC hV' (Nat.le_add_right _ _)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i : Fin k, (f' ^ (i : ℕ)).1 = (f ^ (i : ℕ)).map ρ := fun i => by
    rw [← convex_measure_eq_lem_66, map_pow, convex_measure_eq_lem_66, ← hf', Subalgebra.coe_pow]
  have hE := hI _ _ N' (fun i => pow_mem hf _) deriv_coeff_nat_deg_le_lem_6 hN'
  refine ⟨?_, fun h0 => det_ne_zero_of_matrix_separable_lem hF hA hk hu hN' hT ?_, fun x hx a => ?_⟩
  · rw [(hD _ g k φ' f' hA hk hu.1 hu.2.1).2.1 b h' N T hN, hI h h' N hh hh' hN, eval_mul, eval_C, eval_map]
    have := linear_recurrence_eq_of_matrix_det_lem hF hD hA hk hu hb hM (hχ.map ρ) hD' diff_det_eq_of_matrix_lem_6 hg hT
    rw [← hc] at this
    linear_combination (I h).eval₂ ρ T ^ 2 * this
  · rw [hE, eval_mul, eval_map, h0, mul_zero]
  · have hP : ∀ i, (N'.updateRow i (N a)).det =
        Polynomial.C c' * (I (Function.update (fun i => f ^ (i : ℕ)) i (h a))).map ρ := fun i => by
      refine hI _ (Function.update (fun i => f' ^ (i : ℕ)) i (h' a)) _ (fun j => ?_) (fun j => ?_) fun j => ?_
      all_goals rcases eq_or_ne j i with rfl | hj
      · simpa using hh a
      · simpa [hj] using pow_mem hf _
      · simpa using hh' a
      · simpa only [Function.update_of_ne hj] using deriv_coeff_nat_deg_le_lem_6 j
      · simpa using hN a
      · simpa only [Function.update_of_ne hj, Matrix.updateRow_ne hj] using hN' j
    have := congrArg x (matrix_det_prod_eq_lem_72 hN' (hN a))
    rw [sum_eq_lem_2240 hx, map_mul, core_arithmetic_eq_lem_20908, show x φ' = T from hx, hE] at this
    simp only [hP, eval_mul, eval_C, eval_map, map_pow, mul_assoc, ← Finset.mul_sum] at this
    exact mul_left_cancel₀ hc' this

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
