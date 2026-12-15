module
public import Proofs.TorusFourier.AbelianHeightsNs338MultiTorusFourier
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
open UnitAddTorus MeasureTheory Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

namespace TorusFourierNs10

theorem torus_fourier_cont_le_lem (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : Continuous (multiTorusFourierSum d n a) := by
  unfold multiTorusFourierSum
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (mFourier x).continuous

theorem norm_abs_le_lem_138 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖multiTorusFourierSum d n a t‖ ^ 2 ≤ (coreArithmeticDef_496 d n).card * normSumDef_2 d n a := by
  have h1 : ‖multiTorusFourierSum d n a t‖ ≤ ∑ x ∈ coreArithmeticDef_496 d n, ‖a x‖ := by
    unfold multiTorusFourierSum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((mFourier x).norm_coe_le_norm t).trans_eq mFourier_norm)
  have h2 := sq_sum_le_card_mul_sum_sq (s := coreArithmeticDef_496 d n) (f := fun x => ‖a x‖)
  calc ‖multiTorusFourierSum d n a t‖ ^ 2 ≤ (∑ x ∈ coreArithmeticDef_496 d n, ‖a x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by simpa [normSumDef_2] using h2

theorem card_norm_le_of_torus_lem (p : ℝ) (hp : 4 ≤ p) (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖multiTorusFourierSum d n a t‖ ^ p ≤
      ((coreArithmeticDef_496 d n).card * normSumDef_2 d n a) ^ ((p - 4) / 2) * ‖multiTorusFourierSum d n a t‖ ^ (4 : ℝ) := by
  set r := ‖multiTorusFourierSum d n a t‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hq : 0 ≤ (p - 4) / 2 := by linarith
  have hsplit : r ^ p = (r ^ (2 : ℝ)) ^ ((p - 4) / 2) * r ^ (4 : ℝ) := by
    rw [← Real.rpow_mul hr0, ← Real.rpow_add' hr0 (by linarith)]
    congr 1
    ring
  rw [hsplit]
  gcongr
  rw [Real.rpow_two]
  exact norm_abs_le_lem_138 d n a t

end TorusFourierNs10

open TorusFourierNs10 in
theorem torus_fourier_eq_lem_44 : TorusFourierNs10 := by
  intro p hp d n a
  have hc := torus_fourier_cont_le_lem d n a
  have hint : Integrable fun t => ‖multiTorusFourierSum d n a t‖ ^ (4 : ℝ) :=
    (hc.norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
    (hint.const_mul _) (Filter.Eventually.of_forall fun t => card_norm_le_of_torus_lem p hp d n a t)

end Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
