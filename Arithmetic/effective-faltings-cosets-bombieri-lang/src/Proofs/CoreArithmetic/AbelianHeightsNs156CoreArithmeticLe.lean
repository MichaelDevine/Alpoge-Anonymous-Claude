module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open Polynomial AbcStatement Arithmetic2.V.EffectiveForm

private theorem core_arithmetic_le_lem_4480 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (g : ℕ) :
    2 ^ g * (2 * (g + 1) * g + 2) ≤ G^[5] g := by
  have h₁ : g + 2 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact h.witt_subspace_le_lem_236 g
  have ha : 2 * (g + 1) ≤ G^[2] g := h.tensor_liouville_le_lem_8 (by omega) (by omega)
  have hb : 2 * (g + 1) * g ≤ G^[3] g := h.tensor_liouville_le_lem_8 ha (h.up (h.core_arithmetic_le_lem_262 1 g) (by norm_num))
  have hc : 2 * (g + 1) * g + 2 ≤ G^[4] g :=
    h.log_le_lem_14 hb (h.up (show 2 ≤ G^[1] g by omega) (by norm_num))
  exact h.tensor_liouville_le_lem_8 (h.up (h.core_arithmetic_le_lem_770 (h.core_arithmetic_le_lem_262 1 g)) (by norm_num)) hc

theorem nat_deg_le_lem_256 : IsAbelianHeightsEqPred416 := by
  intro G G' hG witt_subspace_prop_of_mvpoly_poly_lem_138 mvpoly_poly_tot_deg_le_lem_206 g F _ _ P Q hP hPb hQ hQP
  have IsPolyCoeffNatDegLePred6 : Q.natDegree ≤ g := (natDegree_le_of_dvd hQP hP).trans hPb.1
  refine ⟨IsPolyCoeffNatDegLePred6.trans (hG.le (i := 0) le_rfl (by norm_num)), fun k ↦ ?_⟩
  let L := Q.SplittingField
  have : NumberField L := NumberField.of_module_finite F L
  have hsplit := SplittingField.splits Q
  have h_step_hyp_18768 : (Q.map (algebraMap F L)).Monic := hQ.map _
  have hroots : ∀ r ∈ (Q.map (algebraMap F L)).roots, ht r ≤ 2 * ((g : ℝ) + 1) * g + 1 := by
    intro r hr
    have h_eq_hyp_6570 : aeval r Q = 0 := by
      rw [mem_roots h_step_hyp_18768.ne_zero, IsRoot.def] at hr
      rwa [aeval_def, eval₂_eq_eval_map]
    have h_prod_le_hyp_18 : aeval r P = 0 := by
      obtain ⟨c, rfl⟩ := hQP
      simp [h_eq_hyp_6570]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 F L P g g r hP hPb.1 hPb.2 h_prod_le_hyp_18
  have hcoeff := mvpoly_poly_tot_deg_le_lem_206 L _ _ (by positivity) hroots k
  rw [← hsplit.eq_prod_roots_of_monic h_step_hyp_18768, coeff_map, witt_subspace_eq_lem_1570] at hcoeff
  have hcard : (Q.map (algebraMap F L)).roots.card ≤ g := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map]
    exact IsPolyCoeffNatDegLePred6
  have log_height_abs_le_lem : 2 ^ g * (2 * (g + 1) * g + 2) ≤ G' g :=
    hG.le (core_arithmetic_le_lem_4480 hG.1 g) (by norm_num)
  calc ht (Q.coeff k)
      ≤ 2 ^ (Q.map (algebraMap F L)).roots.card * (2 * ((g : ℝ) + 1) * g + 1 + 1) := hcoeff
    _ ≤ 2 ^ g * (2 * ((g : ℝ) + 1) * g + 2) := by
      rw [add_assoc, one_add_one_eq_two]
      gcongr
      norm_num
    _ ≤ G' g := by exact_mod_cast log_height_abs_le_lem

end Corollaries.AbelianHeightsNs156
