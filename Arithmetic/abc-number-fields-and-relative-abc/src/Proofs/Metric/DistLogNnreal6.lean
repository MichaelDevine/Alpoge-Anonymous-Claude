import Proofs.General.AuxLemmas296
import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Metric.DistLogNnrealLe5
import Proofs.Prime.PrimeExpLogLe2

open scoped NNReal BigOperators
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs228
open aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

theorem transfer : AuxNs228 := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨aux_sym_10730, ly, aux_sym_2073⟩ := hy
  obtain ⟨h_step_11047, h_step_46300, h_step_25515⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.aux_sym_139 P y y' with hB
  have hsum := aux_sym_4249.AuxNs1028.AuxNs5013.log_sum_le_of_finset_lem_18 d S.hA S.one_le aux_sym_10730 h_step_11047 ly h_step_46300 B
  have hD0 := d.aux_sym_3481 (aux_sym_10730.box h_step_11047)
  have hη := S.fld_2681
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.aux_sym_139 P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := aux_sym_4249.AuxNs1028.AuxNs6862.log_le_lem_324 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP h_step_55255 => ?_⟩
  · unfold AuxNs1460.aux_sym_5341
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.aux_sym_139 P y y' ≤ S.η := not_lt.1 fun h => h_step_55255 (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := aux_iff_lem_984.2 ly
    have h_step_470 := aux_iff_lem_984.2 h_step_46300
    obtain ⟨h1, h2⟩ := d.dist_le_lem_179 one_pos aux_sym_10730 h_step_11047 my h_step_470 P
    have c0 := aux_sym_279.aux_le_lem_7000 P y y'
    have h_step_12408 : (0 : ℝ) ≤ S.aux_sym_4644 := Nat.cast_nonneg _
    have h_step_20430 : 0 ≤ 8 * (S.aux_sym_4644 : ℝ) * S.η := by positivity
    have aux_sym_6778 : S.aux_sym_79 ^ 2 = 8 * (S.aux_sym_4644 : ℝ) * S.η := Real.sq_sqrt h_step_20430
    have h_step_35349 : 0 ≤ S.aux_sym_79 := Real.sqrt_nonneg _
    have key : 8 * (S.aux_sym_4644 : ℝ) * A.aux_sym_139 P y y' ≤ 8 * (S.aux_sym_4644 : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [aux_sym_10020.aux_sym_6129, aux_sym_279.aux_eq_lem_7953] at h2'
    have d0 := dist_nonneg (x := A.auxDef_6224 P y) (y := A.auxDef_6224 P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y')
          = √(dist (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.aux_sym_4644 : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.aux_sym_79 := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') ^ 2 + S.aux_sym_79 ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 h_step_35349]
    · nlinarith

theorem aux_lem_28154 : auxDef_9644 := fun _ _ => transfer

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs228
