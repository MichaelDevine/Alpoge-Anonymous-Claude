import Mathlib

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs3570

variable {R : Type} [CommRing R]

private lemma deriv_coeff_eq_lem (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private noncomputable def derivCoeffDef (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f

private lemma supp_coeff_subset_lem_2 (f : R⸨X⸩) (n : ℤ) : (derivCoeffDef f).coeff n = (n : R) * f.coeff n := by
  rw [derivCoeffDef, HahnSeries.coeff_single_mul, one_mul, deriv_coeff_eq_lem]
  simp

private lemma supp_subset_lem_34 (f : R⸨X⸩) : (derivCoeffDef f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support] at hn ⊢
  intro h
  apply hn
  rw [supp_coeff_subset_lem_2, h, mul_zero]

private lemma supp_coeff_eq_lem_4 (f g : R⸨X⸩) : derivCoeffDef (f * g) = derivCoeffDef f * g + f * derivCoeffDef g := by
  ext n
  rw [HahnSeries.coeff_add, supp_coeff_subset_lem_2,
    HahnSeries.coeff_mul_left' f.isPWO_support (supp_subset_lem_34 f),
    HahnSeries.coeff_mul_right' g.isPWO_support (supp_subset_lem_34 g), HahnSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [supp_coeff_subset_lem_2, supp_coeff_subset_lem_2, ← hij.2.2]
  push_cast
  ring

private lemma deriv_eq_lem_862 (f : R⸨X⸩) :
    LaurentSeries.derivative R f = HahnSeries.single (-1 : ℤ) (1 : R) * derivCoeffDef f := by
  rw [derivCoeffDef, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem deriv_eq_lem_4 (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) =
      LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  rw [deriv_eq_lem_862 (f * g), supp_coeff_eq_lem_4, deriv_eq_lem_862 f, deriv_eq_lem_862 g]
  ring

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.CoreArithmeticNs2700.CoreArithmeticNs3570
