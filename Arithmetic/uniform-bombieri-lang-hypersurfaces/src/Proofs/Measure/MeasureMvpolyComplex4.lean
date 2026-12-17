import Proofs.Measure.MeasureMvpolyPolyEqZero2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem aux_lem_5744 : auxDef_7636 := by
  intro sh lm n X _ U ι _ f m h_step_30717 r b hU hf hr hb ξ
  have h₀ := hb h_step_30717 (mem_closedBall_self hr.le)
  have hb₀ : 0 ≤ b := le_trans (finsum_nonneg fun x => finsum_nonneg fun _ => aux_sym_6697 _) h₀.2
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · rw [eq_of_mvpoly_eval_lem_2 hU hξ, finsum_mem_empty]
    positivity
  rcases le_or_gt ‖ξ - h_step_30717‖ r with hle | hlt
  · exact (hb ξ (mem_closedBall_iff_norm.2 hle)).2.trans (le_mul_of_one_le_right hb₀ (one_le_pow₀ (le_max_left _ _)))
  set t := ‖ξ - h_step_30717‖ / r with ht
  have ht₁ : 1 ≤ t := (one_le_div hr).2 hlt.le
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le ht₁).ne'
  have aux_sym_1982 : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg (zero_le_one.trans ht₁)
  set v := (t : ℂ)⁻¹ • (ξ - h_step_30717) with aux_sym_6589
  have h_step_48820 : ‖v‖ = r := by
    have := (hr.trans hlt).ne'
    rw [aux_sym_6589, norm_smul, norm_inv, aux_sym_1982, ht]
    field_simp
  have aux_sym_7472 : ∀ s : ℂ, ‖s‖ ≤ 1 → h_step_30717 + s • v ∈ closedBall h_step_30717 r := fun s hs => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, h_step_48820]
    exact mul_le_of_le_one_left hr.le hs
  have he : h_step_30717 + (t : ℂ) • v = ξ := by rw [aux_sym_6589, smul_inv_smul₀ ht₀, add_sub_cancel]
  have hT := MeasureMvpolyNs19.mvpoly_complex_eq_zero_lem_17 h₀.1 v
  obtain ⟨C, hC⟩ := MeasureMvpolyNs19.complex_norm_le_lem_148 sh hU hf h_step_30717 v
  have key := lm hT.toFinset (fun s => ∑ᶠ x ∈ U.aux_sym_124 (h_step_30717 + s • v), aux_sym_273 f x) m b C
    (fun s hs => not_le.1 fun h => (hb _ (aux_sym_7472 s h)).1 (hT.mem_toFinset.1 hs))
    (fun s hs => MeasureMvpolyNs19.complex_analytic_eq_of_mvpoly_lem_4 sh hU (fun i => (hf i).1) h_step_30717 v fun h => hs (hT.mem_toFinset.2 h))
    (fun s _ => hC s) (fun s hs => (hb _ (aux_sym_7472 s hs.le)).2) t
    (fun h => hξ (he ▸ hT.mem_toFinset.1 h)) (aux_sym_1982.symm ▸ ht₁)
  rwa [he, aux_sym_1982, ← max_eq_right ht₁] at key

end aux_sym_5167.aux_sym_7962.AuxNs362
