import Proofs.Metric.ZmodDistNnreal5
import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Metric.DistLogNnrealLe5
import Proofs.Prime.PrimeExpLogLe2

namespace aux_sym_4781.AuxNs6801

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

def distDef_4 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (y y' : A.M.F), S.AuxNs4488 y → S.AuxNs4488 y' →
    S.AuxNs6862 S.auxDef_1307 fun P => A.aux_sym_139 P y y' ≤ S.η ∧
      dist (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') ≤ S.auxDef_9810 ∧
      dist y y' ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') + S.auxDef_9810 ∧
      aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P y') ≤ aux_sym_6129 y y' + S.auxDef_9810 ^ 2 / 2

theorem aux_lem_21663 : distDef_4 := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨aux_sym_10730, ly, h_step_12033⟩ := hy
  obtain ⟨h_step_11047, h_step_46300, h_step_36128⟩ := hy'
  set B : Finset Nat.Primes := S.aux_sym_5528.filter fun P => S.η < A.aux_sym_139 P y y'
  have hsum := AuxNs5013.log_sum_le_of_finset_lem_18 d S.aux_sym_9712 S.fld_1139 aux_sym_10730 h_step_11047 ly h_step_46300 B
  have hD0 := d.aux_sym_3481 (aux_sym_10730.box h_step_11047)
  have hη := S.fld_2681
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.aux_sym_139 P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := AuxNs6862.log_le_lem_324 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP h_step_55255 => ?_⟩
  · unfold AuxNs2854.auxDef_1307
    rw [le_div_iff₀ hη]
    nlinarith
  have hc : A.aux_sym_139 P y y' ≤ S.η := not_lt.1 fun h => h_step_55255 (Finset.mem_filter.2 ⟨hP, h⟩)
  obtain ⟨h1, h2⟩ := d.dist_le_lem_179 one_pos aux_sym_10730 h_step_11047 (aux_iff_lem_984.2 ly) (aux_iff_lem_984.2 h_step_46300) P
  have c0 := aux_sym_279.aux_le_lem_7000 P y y'
  have h_step_20430 : 0 ≤ 8 * (S.aux_sym_1745 : ℝ) * S.η := by positivity
  have aux_sym_6778 : S.auxDef_9810 ^ 2 = 8 * (S.aux_sym_1745 : ℝ) * S.η := Real.sq_sqrt h_step_20430
  have h_step_35349 : 0 ≤ S.auxDef_9810 := Real.sqrt_nonneg _
  have key : 8 * (S.aux_sym_1745 : ℝ) * A.aux_sym_139 P y y' ≤ 8 * (S.aux_sym_1745 : ℝ) * S.η := by gcongr
  simp only [aux_sym_10020.aux_sym_6129, aux_sym_279.aux_eq_lem_7953] at h2
  have d0 := dist_nonneg (x := A.auxDef_6224 P y) (y := A.auxDef_6224 P y')
  refine ⟨hc, Real.le_sqrt_of_sq_le (h1.trans key), ?_, ?_⟩
  · have hsq : dist y y' ^ 2 ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') ^ 2 + S.auxDef_9810 ^ 2 :=
      by nlinarith
    nlinarith [mul_nonneg d0 h_step_35349]
  · simp only [aux_sym_10020.aux_sym_6129, aux_sym_279.aux_eq_lem_7953]
    nlinarith

end aux_sym_4781.AuxNs6801
