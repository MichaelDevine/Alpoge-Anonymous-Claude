module
public import Proofs.NumberField.NumberFieldMvpolyPoly86

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_6925 {G : ℕ → ℕ} (h : aux_sym_8606 G) (g : ℕ) :
    2 ^ g * (2 * (g + 1) * g + 2) ≤ G^[5] g := by
  have h₁ : g + 2 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact h.aux_le_lem_2123 g
  have ha : 2 * (g + 1) ≤ G^[2] g := h.aux_sym_351 (by omega) (by omega)
  have hb : 2 * (g + 1) * g ≤ G^[3] g := h.aux_sym_351 ha (h.up (h.aux_sym_582 1 g) (by norm_num))
  have hc : 2 * (g + 1) * g + 2 ≤ G^[4] g :=
    h.aux_sym_266 hb (h.up (show 2 ≤ G^[1] g by omega) (by norm_num))
  exact h.aux_sym_351 (h.up (h.aux_sym_1341 (h.aux_sym_582 1 g)) (by norm_num)) hc

theorem aux_lem_30119 : auxDef_4940 := by
  intro G G' hG aux_sym_5102 aux_sym_8200 g F _ _ P Q hP hPb hQ hQP
  have aux_sym_8921 : Q.natDegree ≤ g := (natDegree_le_of_dvd hQP hP).trans hPb.1
  refine ⟨aux_sym_8921.trans (hG.le (i := 0) le_rfl (by norm_num)), fun k ↦ ?_⟩
  let L := Q.SplittingField
  have : NumberField L := NumberField.of_module_finite F L
  have hsplit := SplittingField.splits Q
  have h_step_16576 : (Q.map (algebraMap F L)).Monic := hQ.map _
  have hroots : ∀ r ∈ (Q.map (algebraMap F L)).roots, ht r ≤ 2 * ((g : ℝ) + 1) * g + 1 := by
    intro r hr
    have h_step_37700 : aeval r Q = 0 := by
      rw [mem_roots h_step_16576.ne_zero, IsRoot.def] at hr
      rwa [aeval_def, eval₂_eq_eval_map]
    have h_step_50477 : aeval r P = 0 := by
      obtain ⟨c, rfl⟩ := hQP
      simp [h_step_37700]
    exact aux_sym_5102 F L P g g r hP hPb.1 hPb.2 h_step_50477
  have hcoeff := aux_sym_8200 L _ _ (by positivity) hroots k
  rw [← hsplit.eq_prod_roots_of_monic h_step_16576, coeff_map, alg_hom_eq_of_number_field_lem_2] at hcoeff
  have hcard : (Q.map (algebraMap F L)).roots.card ≤ g := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map]
    exact aux_sym_8921
  have aux_sym_1276 : 2 ^ g * (2 * (g + 1) * g + 2) ≤ G' g :=
    hG.le (aux_le_lem_6925 hG.1 g) (by norm_num)
  calc ht (Q.coeff k)
      ≤ 2 ^ (Q.map (algebraMap F L)).roots.card * (2 * ((g : ℝ) + 1) * g + 1 + 1) := hcoeff
    _ ≤ 2 ^ g * (2 * ((g : ℝ) + 1) * g + 2) := by
      rw [add_assoc, one_add_one_eq_two]
      gcongr
      norm_num
    _ ≤ G' g := by exact_mod_cast aux_sym_1276

end AuxNs3019.AuxNs1893
