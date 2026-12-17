import Mathlib

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs4633.LaurentFinsetNs

variable {R : Type} [CommRing R]

private lemma coeff_eq_of_laurent_lem (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private noncomputable def laurentDef_6 (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f

private lemma coeff_eq_of_laurent_lem_3 (f : R⸨X⸩) (n : ℤ) : (laurentDef_6 f).coeff n = (n : R) * f.coeff n := by
  rw [laurentDef_6, HahnSeries.coeff_single_mul, one_mul, coeff_eq_of_laurent_lem]
  simp

private lemma subset_of_laurent_lem (f : R⸨X⸩) : (laurentDef_6 f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support] at hn ⊢
  intro h
  apply hn
  rw [coeff_eq_of_laurent_lem_3, h, mul_zero]

private lemma eq_of_laurent_lem_14 (f g : R⸨X⸩) : laurentDef_6 (f * g) = laurentDef_6 f * g + f * laurentDef_6 g := by
  ext n
  rw [HahnSeries.coeff_add, coeff_eq_of_laurent_lem_3,
    HahnSeries.coeff_mul_left' f.isPWO_support (subset_of_laurent_lem f),
    HahnSeries.coeff_mul_right' g.isPWO_support (subset_of_laurent_lem g), HahnSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun aux_sym_9412 hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [coeff_eq_of_laurent_lem_3, coeff_eq_of_laurent_lem_3, ← hij.2.2]
  push_cast
  ring

private lemma aux_sym_10724 (f : R⸨X⸩) :
    LaurentSeries.derivative R f = HahnSeries.single (-1 : ℤ) (1 : R) * laurentDef_6 f := by
  rw [laurentDef_6, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem laurent_lem (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) =
      LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  rw [aux_sym_10724 (f * g), eq_of_laurent_lem_14, aux_sym_10724 f, aux_sym_10724 g]
  ring

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs4633.LaurentFinsetNs
