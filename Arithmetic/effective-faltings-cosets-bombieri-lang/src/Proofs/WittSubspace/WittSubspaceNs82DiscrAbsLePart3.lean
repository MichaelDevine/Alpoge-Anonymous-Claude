import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open NumberField Module Arithmetic2.WittSubspaceNs70

namespace WittSubspaceNs220

theorem discr_abs_le_lem_10 (F : Type) [Field F] [NumberField F] : 0 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discrLogAbsDef_6
  linarith

theorem sum_le_lem_828 {ι : Type} [Fintype ι] (m u : ι → ℝ) (hm : ∀ v, 1 ≤ m v) (hu : ∀ v, 0 ≤ u v) (w : ι) :
    u w ≤ ∑ v, m v * u v := by
  calc u w ≤ m w * u w := le_mul_of_one_le_left (hu w) (hm w)
    _ ≤ ∑ v, m v * u v :=
      Finset.single_le_sum (f := fun v => m v * u v)
        (fun v _ => mul_nonneg (le_trans zero_le_one (hm v)) (hu v)) (Finset.mem_univ w)

end WittSubspaceNs220

open WittSubspaceNs220 in
theorem witt_subspace_eq_lem_3116 : WittSubspaceNs220 := by
  intro hP F _ _ x y hy mvpoly_poly_ideal_exists_lem_42 w
  set h := AbcStatement.ht ((x : F) / y)
  set t : InfinitePlace F → ℝ := fun v => Real.log (max (v (x : F)) (v (y : F))) with ht
  have hsum := hP F x y hy
  have hN : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) := Real.log_natCast_nonneg _
  have h_step_hyp_6248 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_step_hyp_50860 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + discrLogAbsDef_6 F - t v) ≤ finrank ℚ F * discrLogAbsDef_6 F := by
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + discrLogAbsDef_6 F - t v) =
        (∑ v : InfinitePlace F, (v.mult : ℝ)) * (h + discrLogAbsDef_6 F) - ∑ v : InfinitePlace F, (v.mult : ℝ) * t v := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, h_step_hyp_6248]
    simp only [ht]
    linarith
  have hw := sum_le_lem_828 (fun v : InfinitePlace F => (v.mult : ℝ)) (fun v => h + discrLogAbsDef_6 F - t v)
    (fun v => InfinitePlace.one_le_mult) (fun v => by simp only [ht]; linarith [mvpoly_poly_ideal_exists_lem_42 v]) w
  have hL := discr_abs_le_lem_10 F
  simp only [ht] at hw
  linarith

end Arithmetic2.WittSubspaceNs82
