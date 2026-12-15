import Mathlib
import Proofs.WittSubspace.ConvexMeasureNs86Deriv2
import Proofs.ConvexMeasure.ConvexMeasureNs86ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs86Norm12

namespace Deduction.ZetaLSeriesNs44.ConvexMeasureNs86

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def zmodDef_6 (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) (x : ℝ) : ℂ :=
  (if v ∈ A then (x : ℂ) else 1) * exp (-((Real.pi * y v.1 * x ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (x * b.1 v) : ℝ) : ℂ) * I)

private noncomputable def submoduleDef (y : InfinitePlace K → ℝ) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) (u : ℂ) : ℂ :=
  exp (-((Real.pi * (2 * y w.1) * ‖u‖ ^ 2 : ℝ) : ℂ)) *
    exp (-((2 * Real.pi * (2 * (u * b.2 w).re) : ℝ) : ℂ) * I)

private lemma convex_measure_eq_lem_5958 (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (b z : mixedSpace K) :
    matrix_linear_dvd_of_ideal_prime_lem K A y z * exp (-((2 * Real.pi * derivDef_2 K z b : ℝ) : ℂ) * I) =
      (∏ v, zmodDef_6 A y b v (z.1 v)) * ∏ w, submoduleDef y b w (z.2 w) := by
  simp only [zmodDef_6, submoduleDef, matrix_linear_dvd_of_ideal_prime_lem, derivDef_2]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_sum]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, neg_add, ← Finset.sum_neg_distrib]
  ring

private lemma integrable_prop_of_inf_place_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    Integrable (zmodDef_6 A y b v) := by
  by_cases h : v ∈ A
  · refine (convex_measure_prop_of_integrable_lem_6 (y v.1) (hy _) (b.1 v)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [zmodDef_6, h, ite_true]
  · refine (convex_measure_prop_of_integrable_lem_4 (y v.1) (hy _) (b.1 v)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [zmodDef_6, h, ite_false, one_mul]

omit [NumberField K] in
private lemma integrable_prop_of_inf_place_lem_2 (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) : Integrable (submoduleDef y b w) :=
  norm_prop_of_integrable_lem (y w.1) (hy _) (b.2 w)

private lemma integral_mem_of_inf_place_lem (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (hy : ∀ v, 0 < y v) (b : mixedSpace K) (v : {v : InfinitePlace K // v.IsReal}) :
    ∫ x, zmodDef_6 A y b v x = (if v ∈ A then -I else 1) * (if v ∈ A then (((y v.1)⁻¹ : ℝ) : ℂ) else 1) *
      (if v ∈ A then ((b.1 v : ℝ) : ℂ) else 1) * ((y v.1 ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ)) := by
  by_cases h : v ∈ A
  · simp only [zmodDef_6, h, ite_true]
    rw [convex_measure_eq_of_integral_lem_14 (y v.1) (hy _) (b.1 v)]
    have h32 : y v.1 ^ (-(3 : ℝ) / 2) = y v.1 ^ (-(1 : ℝ) / 2) * (y v.1)⁻¹ := by
      rw [show (-(3 : ℝ) / 2) = -(1 : ℝ) / 2 + (-1) by norm_num, Real.rpow_add (hy _),
        Real.rpow_neg_one]
    rw [h32]
    push_cast
    ring
  · simp only [zmodDef_6, h, ite_false, one_mul]
    rw [convex_measure_eq_of_integral_lem_2 (y v.1) (hy _) (b.1 v)]

omit [NumberField K] in
private lemma norm_integral_eq_of_inf_place_lem (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    ∫ u, submoduleDef y b w u = (((2 * y w.1)⁻¹ : ℝ) : ℂ) *
      exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) :=
  norm_eq_of_integral_lem (y w.1) (hy _) (b.2 w)

theorem integrable_prop_of_inf_place_lem_4 (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    Integrable fun z ↦ matrix_linear_dvd_of_ideal_prime_lem K A y z * exp (-((2 * Real.pi * derivDef_2 K z b : ℝ) : ℂ) * I) := by
  have h1 : Integrable (fun x : ({w : InfinitePlace K // w.IsReal} → ℝ) ↦ ∏ v, zmodDef_6 A y b v (x v)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun v ↦ integrable_prop_of_inf_place_lem A y hy b v)
  have h2 : Integrable (fun u : ({w : InfinitePlace K // w.IsComplex} → ℂ) ↦ ∏ w, submoduleDef y b w (u w)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun w ↦ integrable_prop_of_inf_place_lem_2 y hy b w)
  have h3 := h1.mul_prod h2
  simp_rw [convex_measure_eq_lem_5958]
  exact h3

theorem inf_place_card_prod_mem_lem (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) (b : mixedSpace K) :
    integralDef K (matrix_linear_dvd_of_ideal_prime_lem K A y) b =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        matrix_linear_dvd_of_ideal_prime_lem K A (fun v ↦ (y v)⁻¹) b := by
  have matrix_linear_eq_lem_5150 : (∏ v : {v : InfinitePlace K // v.IsReal},
        exp (-((Real.pi * (y v.1)⁻¹ * b.1 v ^ 2 : ℝ) : ℂ))) *
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        exp (-((Real.pi * (2 * (y w.1)⁻¹) * ‖b.2 w‖ ^ 2 : ℝ) : ℂ)) =
      exp (-((Real.pi * (∑ v, (y v.1)⁻¹ * b.1 v ^ 2 + ∑ w, 2 * (y w.1)⁻¹ * ‖b.2 w‖ ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    push_cast
    rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc : ∀ t : ℝ, t ^ (-(2 : ℝ) / 2) = t⁻¹ := fun t ↦ by
    rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hL : integralDef K (matrix_linear_dvd_of_ideal_prime_lem K A y) b =
      (∏ v, ∫ x, zmodDef_6 A y b v x) * ∏ w, ∫ u, submoduleDef y b w u := by
    unfold integralDef
    simp_rw [convex_measure_eq_lem_5958]
    have := integral_prod_mul (μ := (volume : Measure ({w : InfinitePlace K // w.IsReal} → ℝ)))
      (ν := (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)))
      (fun x ↦ ∏ v, zmodDef_6 A y b v (x v)) (fun u ↦ ∏ w, submoduleDef y b w (u w))
    rw [integral_fintype_prod_volume_eq_prod (fun v ↦ zmodDef_6 A y b v),
      integral_fintype_prod_volume_eq_prod (fun w ↦ submoduleDef y b w)] at this
    exact this
  rw [hL]
  simp only [integral_mem_of_inf_place_lem A y hy b, norm_integral_eq_of_inf_place_lem y hy b, Finset.prod_mul_distrib, Fintype.prod_ite_mem,
    Finset.prod_const]
  simp only [matrix_linear_dvd_of_ideal_prime_lem]
  rw [← matrix_linear_eq_lem_5150, prod_eq_prod_mul_prod]
  simp only [mult_isReal, mult_isComplex, Nat.cast_one, Nat.cast_ofNat, hc, mul_inv]
  push_cast
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, nrComplexPlaces]
  ring

end Deduction.ZetaLSeriesNs44.ConvexMeasureNs86
