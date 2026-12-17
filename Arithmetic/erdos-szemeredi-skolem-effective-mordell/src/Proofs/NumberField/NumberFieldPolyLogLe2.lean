module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly52
import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Polynomial aux_sym_4157

private theorem log_sum_le_of_number_field_lem {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [aux_le_lem_992 (g a) (∑ i ∈ s, g i)]

theorem aux_lem_12241 : numberFieldPolyCoeffDef_14 := by
  intro F _ _ p p' e e' H H' hH h_step_47210 hp hp' hpc h_step_37284 n
  have hpos : 0 ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') := by positivity
  by_cases hn : n ≤ e + e'
  · rw [coeff_mul]
    refine (log_sum_le_of_number_field_lem _ _).trans ?_
    have aux_sym_5417 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h_step_12338 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2 ≤ 1 + H + H' := by
      intro x _
      linarith [aux_sym_8418 (p.coeff x.1) (p'.coeff x.2), hpc x.1, h_step_37284 x.2]
    have h_step_40890 : (n : ℝ) + 1 ≤ ((e : ℝ) + e' + 2) ^ 2 := by
      have h1 : (n : ℝ) ≤ e + e' := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ e + e' := by positivity
      nlinarith
    calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          (ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2)
        ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal n, (1 + H + H') := Finset.sum_le_sum h_step_12338
      _ = ((n : ℝ) + 1) * (1 + H + H') := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') :=
        mul_le_mul_of_nonneg_right h_step_40890 (by linarith)
  · replace hn := Nat.lt_of_not_le hn
    have aux_sym_8921 : (p * p').natDegree < n :=
      lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hp')) hn
    rw [coeff_eq_zero_of_natDegree_lt aux_sym_8921, aux_sym_2091]
    exact hpos

end AuxNs3019.AuxNs6255
