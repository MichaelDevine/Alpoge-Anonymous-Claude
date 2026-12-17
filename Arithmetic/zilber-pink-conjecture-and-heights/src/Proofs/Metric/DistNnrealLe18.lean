module

public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Metric.DistNnrealEq9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020

theorem le_of_nnreal_lem_67 {A : aux_sym_279} (h : AuxNs943 A) (P : Nat.Primes) (y z : A.M.F) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).aux_sym_344 (s • z)) ≤
      s * aux_sym_6129 (A.auxDef_6224 P y).aux_sym_2728 (A.auxDef_6224 P z).aux_sym_2728 + 2 * aux_sym_2804 y.aux_sym_2728 := by
  set v := A.pl P with aux_sym_6589
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := v.aux_sym_1852
  have hy0 : 0 ≤ aux_sym_2804 y.aux_sym_2728 := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * aux_sym_2804 y.aux_sym_2728 + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp aux_sym_6440.aux_lem_17952 z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have aux_sym_6653 : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := le_of_nnreal_lem_92 h P y z₀ hfin s
  have h_step_13830 : dist (v.aux_sym_344 (s • z)) (v.aux_sym_344 (s • z₀)) ≤ s * dist z z₀ :=
    ((v.dist_nnreal_eq_zero_lem _ _).1).trans ((aux_sym_6440.dist_le_lem_184 hm _ _).trans (le_of_eq (aux_sym_10020.aux_sym_9889 s z z₀)))
  have h1 := dist_le_lem_84 v y (v.dist_nnreal_eq_zero_lem (s • z) (s • z)).2.1 (v.dist_nnreal_eq_zero_lem (s • z₀) (s • z₀)).2.1
  have h_step_48525 : v.b y (v.aux_sym_344 (s • z)) ≤ v.b y (v.aux_sym_344 (s • z₀)) + aux_sym_2804 y.aux_sym_2728 * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left h_step_13830 hy0]
  have h3 := dist_le_lem_5 (A.auxDef_6224 P y).aux_sym_2728 (A.auxDef_6224 P z₀).aux_sym_2728 (A.auxDef_6224 P z).aux_sym_2728
  have hdr : dist (A.auxDef_6224 P z₀).aux_sym_2728 (A.auxDef_6224 P z).aux_sym_2728 ≤ dist z z₀ := by
    rw [aux_eq_lem_15004, aux_eq_lem_15004]
    have h4 := (aux_sym_279.aux_lem_20003 P).dist_le_mul z₀.aux_sym_2728 z.aux_sym_2728
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((aux_sym_6440.dist_le_lem_184 hm z₀ z).trans ?_)
    rw [dist_comm]
  have hnr : aux_sym_2804 (A.auxDef_6224 P y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := by
    rw [aux_eq_lem_15004, aux_sym_279.aux_eq_lem_7953]
  rw [hnr] at h3
  have h5 : aux_sym_6129 (A.auxDef_6224 P y).aux_sym_2728 (A.auxDef_6224 P z₀).aux_sym_2728 ≤ aux_sym_6129 (A.auxDef_6224 P y).aux_sym_2728 (A.auxDef_6224 P z).aux_sym_2728 + aux_sym_2804 y.aux_sym_2728 * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have aux_sym_10106 : (s : ℝ) * aux_sym_6129 (A.auxDef_6224 P y).aux_sym_2728 (A.auxDef_6224 P z₀).aux_sym_2728 ≤
      s * aux_sym_6129 (A.auxDef_6224 P y).aux_sym_2728 (A.auxDef_6224 P z).aux_sym_2728 + s * (aux_sym_2804 y.aux_sym_2728 * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * aux_sym_2804 y.aux_sym_2728 * dist z z₀ ≤ ε := by
    have h_step_21241 : 2 * s * aux_sym_2804 y.aux_sym_2728 * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) aux_sym_6653
    have h_step_256 : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, h_step_48525, aux_sym_10106, h7]

end aux_sym_9833
