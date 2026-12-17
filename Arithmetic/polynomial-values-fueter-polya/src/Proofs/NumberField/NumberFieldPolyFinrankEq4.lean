module
public import Proofs.NumberField.NumberFieldPolyFinrank5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame.AuxNs1028
open Polynomial NumberField Height Module aux_sym_5167.AuxNs4620.Frame

namespace AuxNs1385

theorem finrank_alg_hom_eq_lem_22 (hB : numberFieldFinrankAlgHomDef_16) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hB F L ![x, 1]]
  congr 1
  funext i
  fin_cases i <;> simp

theorem le_of_number_field_poly_lem_14 {F : Type} [Field F] [NumberField F] (g : F[X]) : 0 ≤ numberFieldPolyDef_25 g :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

theorem eval_prod_eq_zero_lem_2 {L : Type} [Field L] {M : ℕ} (e : Fin M → L) (i : Fin M) :
    (∏ j, (X - C (e j))).eval (e i) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end AuxNs1385

open AuxNs1385 in
theorem aux_lem_2033 : AuxNs1385 := by
  intro hS hC hB hM hE M hM3
  obtain ⟨A', hA'⟩ := hS M hM3
  set B := max A' 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAB : A' ≤ B := le_max_left _ _
  refine ⟨M * B + M * Real.log 2 + B + 1, ?_⟩
  intro F _ _ f h_step_16576 aux_sym_8921 hsep h0 h1 η hη h_step_25833 h_step_21851
  subst aux_sym_8921
  obtain ⟨L, _, _, _, e, he, hfe⟩ := hE F f h_step_16576 hsep
  set k : ℕ := finrank F L with hk
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast Module.finrank_pos
  have h_step_40507 : (finrank ℚ L : ℝ) = finrank ℚ F * k := by
    rw [hk, ← Module.finrank_mul_finrank ℚ F L]; push_cast; ring
  have h_step_32230 : 0 ≤ η := (le_of_number_field_poly_lem_14 f).trans hη
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_step_11388 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h_step_11016 : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have aux_sym_1515 : ∀ x : F, (∏ j, (X - C (e j))).eval (algebraMap F L x) = algebraMap F L (f.eval x) := by
    intro x; rw [← hfe, eval_map_apply]
  have aux_sym_5102 : ∀ x : F, f.eval x ≠ 0 → ∀ j, e j ≠ algebraMap F L x := by
    intro x hx j hj
    have := eval_prod_eq_zero_lem_2 e j
    rw [hj, aux_sym_1515] at this
    exact hx ((map_eq_zero_iff _ (algebraMap F L).injective).1 this)
  have h_step_45126 : numberFieldPolyDef_25 (∏ j, (X - C (e j))) ≤ k * η := by
    rw [← hfe, (hM F L).1]; exact mul_le_mul_of_nonneg_left hη h_step_17142.le
  have aux_sym_2202 : ∀ t : F, aux_decl_633 (∏ j, (X - C (e j))) (algebraMap F L t) = k * aux_decl_633 f t := by
    intro t; rw [← hfe, (hM F L).2]
  have h_step_37209 : aux_decl_633 (∏ j, (X - C (e j))) 0 ≤ k * η := by
    rw [← map_zero (algebraMap F L), aux_sym_2202]; exact mul_le_mul_of_nonneg_left h_step_25833 h_step_17142.le
  have h_step_10108 : aux_decl_633 (∏ j, (X - C (e j))) 1 ≤ k * η := by
    rw [← map_one (algebraMap F L), aux_sym_2202]; exact mul_le_mul_of_nonneg_left h_step_21851 h_step_17142.le
  have he0 : ∀ j, e j ≠ 0 := fun j => by simpa using aux_sym_5102 0 h0 j
  have he1 : ∀ j, e j ≠ 1 := fun j => by simpa using aux_sym_5102 1 h1 j
  obtain ⟨hroots, h_step_13494⟩ := hA' L e he he0 he1 (k * η) h_step_45126 h_step_37209 h_step_10108
  constructor
  · intro i
    have hci := hC L e i
    rw [← hfe, coeff_map, finrank_alg_hom_eq_lem_22 hB] at hci
    have hsum : ∑ j, logHeight₁ (e j) ≤ f.natDegree * (A' * (finrank ℚ L + k * η)) := by
      calc ∑ j, logHeight₁ (e j) ≤ ∑ _j : Fin f.natDegree, A' * (finrank ℚ L + k * η) :=
            Finset.sum_le_sum fun j _ => hroots j
        _ = _ := by simp
    have h_step_7688 : k * logHeight₁ (f.coeff i) ≤
        k * (f.natDegree * A' * (finrank ℚ F + η) + f.natDegree * finrank ℚ F * Real.log 2) := by
      rw [h_step_40507] at hci hsum
      linarith
    have hc := le_of_mul_le_mul_left h_step_7688 h_step_17142
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η := by linarith
    have h_step_48525 : f.natDegree * A' * (finrank ℚ F + η) ≤ f.natDegree * B * (finrank ℚ F + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB h_step_11016) hx
    have h2' : f.natDegree * finrank ℚ F * Real.log 2 ≤ f.natDegree * Real.log 2 * (finrank ℚ F + η) := by
      nlinarith [mul_nonneg h_step_11016 h_step_11388]
    nlinarith [mul_nonneg (add_nonneg hB0 zero_le_one) hx]
  · intro t ht
    have h := h_step_13494 (algebraMap F L t) (aux_sym_5102 t ht)
    rw [finrank_alg_hom_eq_lem_22 hB, aux_sym_2202, h_step_40507] at h
    have h_step_7688 : k * logHeight₁ t ≤ k * (A' * (finrank ℚ F + η + aux_decl_633 f t)) := by linarith
    have hc := le_of_mul_le_mul_left h_step_7688 h_step_17142
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η + aux_decl_633 f t := by
      linarith [le_of_number_field_poly_lem_14 (polyEvalDef f t), show aux_decl_633 f t = numberFieldPolyDef_25 (polyEvalDef f t) from rfl]
    have hBA : A' ≤ f.natDegree * B + f.natDegree * Real.log 2 + B + 1 := by
      nlinarith [mul_nonneg h_step_11016 hB0, mul_nonneg h_step_11016 h_step_11388]
    exact hc.trans (mul_le_mul_of_nonneg_right hBA hx)

end aux_sym_5167.AuxNs4620.Frame.AuxNs1028
