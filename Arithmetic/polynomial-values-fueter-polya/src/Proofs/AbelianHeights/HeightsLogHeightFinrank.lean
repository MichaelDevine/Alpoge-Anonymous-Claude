module
public import Proofs.AbelianHeights.HeightsProdStruct4

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
open Polynomial NumberField Height Module Arithmetic2.AbelianHeightsRootsNs.Frame

namespace AbelianHeightsNs108

theorem log_height_finrank_eq_lem_76 (hB : IsLogHeightFinrankEqPred2) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hB F L ![x, 1]]
  congr 1
  funext i
  fin_cases i <;> simp

theorem log_height_prod_eq_zero_lem_2 {F : Type} [Field F] [NumberField F] (g : F[X]) : 0 ≤ logHeightNatDegDef g :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

theorem prod_eq_zero_lem_10 {L : Type} [Field L] {M : ℕ} (e : Fin M → L) (i : Fin M) :
    (∏ j, (X - C (e j))).eval (e i) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end AbelianHeightsNs108

open AbelianHeightsNs108 in
theorem abelian_heights_eq_lem_160 : AbelianHeightsNs108 := by
  intro hS hC hB hM hE M hM3
  obtain ⟨A', hA'⟩ := hS M hM3
  set B := max A' 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAB : A' ≤ B := le_max_left _ _
  refine ⟨M * B + M * Real.log 2 + B + 1, ?_⟩
  intro F _ _ f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 hsep h0 h1 η hη h_lt_hyp_1032 h_le_hyp_6070
  subst IsPolyCoeffNatDegLePred6
  obtain ⟨L, _, _, _, e, he, hfe⟩ := hE F f h_step_hyp_18768 hsep
  set k : ℕ := finrank F L with hk
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_hyp_120 : (finrank ℚ L : ℝ) = finrank ℚ F * k := by
    rw [hk, ← Module.finrank_mul_finrank ℚ F L]; push_cast; ring
  have h_le_hyp_9022 : 0 ≤ η := (log_height_prod_eq_zero_lem_2 f).trans hη
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h_nat_deg_le_hyp_26 : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have zmodDef_48 : ∀ x : F, (∏ j, (X - C (e j))).eval (algebraMap F L x) = algebraMap F L (f.eval x) := by
    intro x; rw [← hfe, eval_map_apply]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x : F, f.eval x ≠ 0 → ∀ j, e j ≠ algebraMap F L x := by
    intro x hx j hj
    have := prod_eq_zero_lem_10 e j
    rw [hj, zmodDef_48] at this
    exact hx ((map_eq_zero_iff _ (algebraMap F L).injective).1 this)
  have h_coeff_eq_hyp_48 : logHeightNatDegDef (∏ j, (X - C (e j))) ≤ k * η := by
    rw [← hfe, (hM F L).1]; exact mul_le_mul_of_nonneg_left hη h_lt_hyp_660.le
  have matrix_linear_exists_lem_288 : ∀ t : F, wittSubspaceDef_406 (∏ j, (X - C (e j))) (algebraMap F L t) = k * wittSubspaceDef_406 f t := by
    intro t; rw [← hfe, (hM F L).2]
  have h_step_hyp_42188 : wittSubspaceDef_406 (∏ j, (X - C (e j))) 0 ≤ k * η := by
    rw [← map_zero (algebraMap F L), matrix_linear_exists_lem_288]; exact mul_le_mul_of_nonneg_left h_lt_hyp_1032 h_lt_hyp_660.le
  have h_eq_hyp_1756 : wittSubspaceDef_406 (∏ j, (X - C (e j))) 1 ≤ k * η := by
    rw [← map_one (algebraMap F L), matrix_linear_exists_lem_288]; exact mul_le_mul_of_nonneg_left h_le_hyp_6070 h_lt_hyp_660.le
  have he0 : ∀ j, e j ≠ 0 := fun j => by simpa using witt_subspace_prop_of_mvpoly_poly_lem_138 0 h0 j
  have he1 : ∀ j, e j ≠ 1 := fun j => by simpa using witt_subspace_prop_of_mvpoly_poly_lem_138 1 h1 j
  obtain ⟨hroots, h_step_hyp_15272⟩ := hA' L e he he0 he1 (k * η) h_coeff_eq_hyp_48 h_step_hyp_42188 h_eq_hyp_1756
  constructor
  · intro i
    have hci := hC L e i
    rw [← hfe, coeff_map, log_height_finrank_eq_lem_76 hB] at hci
    have hsum : ∑ j, logHeight₁ (e j) ≤ f.natDegree * (A' * (finrank ℚ L + k * η)) := by
      calc ∑ j, logHeight₁ (e j) ≤ ∑ _j : Fin f.natDegree, A' * (finrank ℚ L + k * η) :=
            Finset.sum_le_sum fun j _ => hroots j
        _ = _ := by simp
    have h_eq_hyp_1326 : k * logHeight₁ (f.coeff i) ≤
        k * (f.natDegree * A' * (finrank ℚ F + η) + f.natDegree * finrank ℚ F * Real.log 2) := by
      rw [h_finrank_le_hyp_120] at hci hsum
      linarith
    have hc := le_of_mul_le_mul_left h_eq_hyp_1326 h_lt_hyp_660
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η := by linarith
    have h_eq_hyp_8490 : f.natDegree * A' * (finrank ℚ F + η) ≤ f.natDegree * B * (finrank ℚ F + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB h_nat_deg_le_hyp_26) hx
    have h2' : f.natDegree * finrank ℚ F * Real.log 2 ≤ f.natDegree * Real.log 2 * (finrank ℚ F + η) := by
      nlinarith [mul_nonneg h_nat_deg_le_hyp_26 h_log_eq_hyp_6]
    nlinarith [mul_nonneg (add_nonneg hB0 zero_le_one) hx]
  · intro t ht
    have h := h_step_hyp_15272 (algebraMap F L t) (witt_subspace_prop_of_mvpoly_poly_lem_138 t ht)
    rw [log_height_finrank_eq_lem_76 hB, matrix_linear_exists_lem_288, h_finrank_le_hyp_120] at h
    have h_eq_hyp_1326 : k * logHeight₁ t ≤ k * (A' * (finrank ℚ F + η + wittSubspaceDef_406 f t)) := by linarith
    have hc := le_of_mul_le_mul_left h_eq_hyp_1326 h_lt_hyp_660
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η + wittSubspaceDef_406 f t := by
      linarith [log_height_prod_eq_zero_lem_2 (wittSubspaceDef_32 f t), show wittSubspaceDef_406 f t = logHeightNatDegDef (wittSubspaceDef_32 f t) from rfl]
    have hBA : A' ≤ f.natDegree * B + f.natDegree * Real.log 2 + B + 1 := by
      nlinarith [mul_nonneg h_nat_deg_le_hyp_26 hB0, mul_nonneg h_nat_deg_le_hyp_26 h_log_eq_hyp_6]
    exact hc.trans (mul_le_mul_of_nonneg_right hBA hx)

end Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
