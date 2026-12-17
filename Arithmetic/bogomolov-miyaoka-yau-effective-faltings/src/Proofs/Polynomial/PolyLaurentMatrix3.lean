import Proofs.Polynomial.PolyLaurentMatrixNe2
import Proofs.Polynomial.PolyLaurentMatrixEq4
import Proofs.Polynomial.PolyLaurentFilter2

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_15510 : auxDef_9019 := by
  intro hC hG hF hD h_step_27805 h_step_38770 g k d hk
  obtain ⟨c₀, hc₀, h_step_38770⟩ := h_step_38770 k (2 * g) hk
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (c₀ : ℂ) two_pos
  refine ⟨c, fun h => hc₀ (by rw [h, zero_pow two_ne_zero] at hc; exact_mod_cast hc.symm), ?_⟩
  intro R _ C φ f h hV hφ hf hm _ hh
  obtain ⟨χ, I, hχ, hI⟩ := aux_lem_9988 h_step_27805 hV hk hφ hm
  refine ⟨I h, I fun i => f ^ (i : ℕ), fun a i => I (Function.update (fun i => f ^ (i : ℕ)) i (h a)), ?_⟩
  intro ρ φ' f' h' u hφ' hf' hh' hu T hT
  have hV' := ((hC g R C hV).2.2.2.2 ℂ ρ).1
  have hA := hG.1 g _ hV'
  obtain ⟨⟨b, hb⟩, -⟩ := hF _ g k φ' f' hA hk hu.1 hu.2.1
  let e : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), aux_mem_lem_286 _ _⟩
  obtain ⟨M, hM⟩ := hb.matrix_lem_41 e
  obtain ⟨N, hN⟩ := hb.matrix_lem_41 h'
  obtain ⟨N', hN'⟩ := hb.matrix_lem_41 fun i => f' ^ (i : ℕ)
  obtain ⟨c', hc', aux_sym_6395, hI⟩ := hI ρ φ' b e M hφ' hb (fun _ => rfl) hM
  obtain ⟨D, hD', -, hg⟩ := h_step_38770 _ g φ' f' e hA hu.1 hu.2.1 fun a => aux_lem_29748 hC hV' (Nat.le_add_right _ _)
  have aux_sym_5406 : ∀ i : Fin k, (f' ^ (i : ℕ)).1 = (f ^ (i : ℕ)).map ρ := fun i => by
    rw [← eq_of_laurent_ring_hom_lem, map_pow, eq_of_laurent_ring_hom_lem, ← hf', Subalgebra.coe_pow]
  have hE := hI _ _ N' (fun i => pow_mem hf _) aux_sym_5406 hN'
  refine ⟨?_, fun h0 => det_eval_ne_zero_of_poly_lem hF hA hk hu hN' hT ?_, fun x hx a => ?_⟩
  · rw [(hD _ g k φ' f' hA hk hu.1 hu.2.1).2.1 b h' N T hN, hI h h' N hh hh' hN, eval_mul, eval_C, eval_map]
    have := eval_eq_of_poly_matrix_lem hF hD hA hk hu hb hM (hχ.map ρ) hD' aux_sym_6395 hg hT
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
      · simpa only [Function.update_of_ne hj] using aux_sym_5406 j
      · simpa using hN a
      · simpa only [Function.update_of_ne hj, Matrix.updateRow_ne hj] using hN' j
    have := congrArg x (det_sum_eq_of_matrix_lem_28 hN' (hN a))
    rw [aeval_eval_eq_of_poly_lem_22 hx, map_mul, aeval_eval_eq_of_poly_lem_20, show x φ' = T from hx, hE] at this
    simp only [hP, eval_mul, eval_C, eval_map, map_pow, mul_assoc, ← Finset.mul_sum] at this
    exact mul_left_cancel₀ hc' this

end aux_sym_5167.aux_sym_7962.AuxNs5282
