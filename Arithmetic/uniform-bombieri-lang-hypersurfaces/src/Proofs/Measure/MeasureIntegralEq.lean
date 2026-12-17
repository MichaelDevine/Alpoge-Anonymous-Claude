module

public import Proofs.Measure.MeasurableMeasureIntegrableLe
public import Proofs.Measure.MeasurableMeasureIntegrableEq13

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace aux_sym_4249
open aux_sym_10020

theorem aux_eq_lem_15590 {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) : prodDef_43 p q r a b = prodDef_43 p' q' r' a b := by
  have law : measureProdDef p q r = measureProdDef p' q' r' := by
    refine eq_of_measure_lem_9 (aux_lem_24075 _ _ _) (aux_lem_24075 _ _ _) fun s _ t _ => ?_
    rw [exp_eq_lem_104, exp_eq_lem_104]
    congr 2
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [← aux_eq_lem_11806, law, aux_eq_lem_11806]

theorem integral_eq_lem_72 (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂measureProdDef p q r = p ^ 2 := by
  have h := integral_eq_lem_6 p 0 0
  rw [integral_prod_of_continuous_lem _ _ _ (by fun_prop)] at h ⊢
  simpa using h

theorem integral_eq_lem_64 (p q r : ℝ) : ∫ z, z.2 ^ 2 ∂measureProdDef p q r = q ^ 2 + r ^ 2 := by
  have h := integral_eq_lem_6 0 q r
  rw [integral_prod_of_continuous_lem _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h

theorem aux_sym_6440.aux_eq_lem_530 {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = prodDef_43 p q r a b) :
    aux_sym_2804 x ^ 2 = p ^ 2 ∧ aux_sym_6129 x y = p * q ∧ aux_sym_2804 y ^ 2 = q ^ 2 + r ^ 2 := by
  have law : aux_sym_6440.aux_decl_825 x y = measureProdDef p q r :=
    aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => (aux_eq_lem_11806 p q r a b).trans (h a b).symm
  have fst : aux_sym_2804 x ^ 2 = p ^ 2 := by
    rw [aux_sym_6440.integral_eq_lem_94, ← aux_sym_6440.aux_eq_lem_11641 x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_eq_lem_72]
  have snd : aux_sym_2804 y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [aux_sym_6440.integral_eq_lem_94, ← aux_sym_6440.aux_eq_lem_6242 x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_eq_lem_64]
  refine ⟨fst, ?_, snd⟩
  rw [aux_sym_6129, fst, snd, aux_sym_6440.aux_sym_4449, law, integral_eq_lem_6]
  ring

end aux_sym_4249
