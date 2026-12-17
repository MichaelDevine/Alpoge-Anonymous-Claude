module

public import Proofs.Measure.MeasurableMeasureIntegrable61
public import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace aux_sym_4249
open aux_sym_10020

theorem aux_eq_lem_15590 {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) :
    prodDef_43 p q r a b = prodDef_43 p' q' r' a b := by
  rw [← aux_eq_lem_11806, ← aux_eq_lem_11806, eq_of_measure_lem_9 (aux_lem_24075 p q r)
    (aux_lem_24075 p' q' r') fun s _ t _ => ?_]
  have e : (s * p + t * q) ^ 2 + (t * r) ^ 2 = (s * p' + t * q') ^ 2 + (t * r') ^ 2 := by
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [exp_eq_lem_104, exp_eq_lem_104, e]

theorem integral_eq_lem_72 (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂measureProdDef p q r = p ^ 2 := by
  have h := integral_prod_of_continuous_lem p 0 0 (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [integral_eq_lem_6] at h
  simpa [integral_prod_of_continuous_lem p q r (f := fun z => z.1 ^ 2) (by fun_prop)] using h.symm

theorem integral_eq_lem_64 (p q r : ℝ) :
    ∫ z, z.2 ^ 2 ∂measureProdDef p q r = q ^ 2 + r ^ 2 := by
  have h := integral_prod_of_continuous_lem 0 q r (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [integral_eq_lem_6] at h
  simpa [integral_prod_of_continuous_lem p q r (f := fun z => z.2 ^ 2) (by fun_prop), ← neg_add_rev, neg_sq]
    using h.symm

theorem aux_sym_6440.aux_eq_lem_530 {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = prodDef_43 p q r a b) :
    aux_sym_2804 x ^ 2 = p ^ 2 ∧ aux_sym_6129 x y = p * q ∧ aux_sym_2804 y ^ 2 = q ^ 2 + r ^ 2 := by
  have h_step_25479 := eq_of_measure_lem_10 x y fun a b => (aux_eq_lem_11806 p q r a b).trans (h a b).symm
  have hx : aux_sym_2804 x ^ 2 = p ^ 2 := by
    rw [integral_eq_lem_94, ← aux_eq_lem_11641 x y, integral_map (by fun_prop) (by fun_prop), h_step_25479,
      integral_eq_lem_72]
  have hy : aux_sym_2804 y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [integral_eq_lem_94, ← aux_eq_lem_6242 x y, integral_map (by fun_prop) (by fun_prop), h_step_25479,
      integral_eq_lem_64]
  refine ⟨hx, ?_, hy⟩
  rw [aux_sym_10020.aux_sym_6129, hx, hy, aux_sym_4449, h_step_25479, integral_eq_lem_6]
  ring

end aux_sym_4249
