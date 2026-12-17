import Proofs.General.AuxLemmas118
import Proofs.Topology.TendstoNhdsFilterEq4
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureInnerProdTendstoLe2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

namespace AuxNs286
theorem aux_eq_lem_4237 {L : Type*} [aux_sym_7861 L] (u w : aux_sym_6440 L) : (u ⊞₂ w).aux_sym_2728 = u.aux_sym_2728 ⊞₂ w.aux_sym_2728 := by
  symm
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

theorem aux_le_lem_704 {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)
theorem dist_le_lem_355 {x x' : aux_sym_6440 𝔏} {c : ℝ} (h : v.b x' (v.aux_sym_344 x) - aux_sym_6129 x.aux_sym_2728 x'.aux_sym_2728 ≤ c)
    (h' : v.b x (v.aux_sym_344 x') - aux_sym_6129 x'.aux_sym_2728 x.aux_sym_2728 ≤ c) :
    dist x.aux_sym_2728 x'.aux_sym_2728 ^ 2 - 6 * c - 4 * (aux_sym_2804 x.aux_sym_2728 * √c) ≤ dist (v.aux_sym_344 x) (v.aux_sym_344 x') ^ 2 := by
  have short : ∀ y z, dist (v.aux_sym_344 y) (v.aux_sym_344 z) ≤ dist y.aux_sym_2728 z.aux_sym_2728 := fun y z => (v.dist_nnreal_eq_zero_lem y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').aux_sym_2728 = x.aux_sym_2728 ⊞₂ (2 : ℝ≥0) • x'.aux_sym_2728 := by rw [aux_eq_lem_4237, aux_sym_6440.eq_of_nnreal_lem_268]
  have h_step_46832 : aux_sym_6129 x.aux_sym_2728 x'.aux_sym_2728 + 2 * aux_sym_2804 x'.aux_sym_2728 ^ 2 ≤ aux_sym_6129 x'.aux_sym_2728 (x.aux_sym_2728 ⊞₂ (2 : ℝ≥0) • x'.aux_sym_2728) := by
    have := aux_lem_27896 x'.aux_sym_2728 x.aux_sym_2728 ((2 : ℝ≥0) • x'.aux_sym_2728)
    rwa [eq_of_nnreal_lem_359, aux_sym_2604, aux_sym_876, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.aux_sym_344 (x ⊞₂ x')) (v.aux_sym_344 x) ≤ aux_sym_2804 x'.aux_sym_2728 := E.AuxNs124.dist_le_lem_174 v x x'
  have d₁₂ : dist (v.aux_sym_344 (x ⊞₂ x')) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x')) ≤ aux_sym_2804 x'.aux_sym_2728 := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.aux_sym_2728 = x'.aux_sym_2728 ⊞₂ x'.aux_sym_2728 := by
      simpa only [one_smul, one_add_one_eq_two] using (aux_sym_2792 1 1 x'.aux_sym_2728).symm
    rw [two, aux_eq_lem_4237, e]
    simpa only [dist_self, zero_add, dist_eq_lem_127] using dist_lem_19 x.aux_sym_2728 x'.aux_sym_2728 x.aux_sym_2728 (x'.aux_sym_2728 ⊞₂ x'.aux_sym_2728)
  have h_step_14432 : aux_sym_2804 x'.aux_sym_2728 ^ 2 - 2 * (c / 2) ≤ (dist (v.aux_sym_344 x) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine aux_le_lem_704 ?_
    have aux_sym_10973 := (abs_le.1 (E.AuxNs124.dist_le_lem_233 v x' (v.aux_sym_344 x) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.dist_eq_zero_lem_4 x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have aux_sym_3679 : dist (v.aux_sym_344 (x ⊞₂ x')) (mid (v.aux_sym_344 x) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((dist_le_lem_113 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have aux_sym_3399 : aux_sym_2804 x.aux_sym_2728 ^ 2 - 2 * (c + aux_sym_2804 x.aux_sym_2728 * √c) ≤
      dist (v.aux_sym_344 x') (mid (v.aux_sym_344 x) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine aux_le_lem_704 ?_
    have aux_sym_10973 := (abs_le.1 (E.AuxNs124.dist_le_lem_233 v x (v.aux_sym_344 x') (v.aux_sym_344 (x ⊞₂ x')))).1
    have low := (v.dist_eq_zero_lem_4 x (x ⊞₂ x')).1
    have sup := aux_lem_27896 x.aux_sym_2728 x.aux_sym_2728 x'.aux_sym_2728
    have aux_sym_9805 := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.aux_sym_344 x') (v.aux_sym_344 (x ⊞₂ x')) _).trans
      (add_le_add le_rfl aux_sym_3679)) (aux_sym_6881 x.aux_sym_2728)
    rw [aux_eq_lem_4237] at low
    rw [aux_sym_2604] at sup
    rw [aux_sym_876] at h'
    linarith
  have side : dist (v.aux_sym_344 x') (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤ aux_sym_2804 x.aux_sym_2728 ^ 2 + aux_sym_2804 x'.aux_sym_2728 ^ 2 + 2 * aux_sym_6129 x.aux_sym_2728 x'.aux_sym_2728 := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_lem, aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, NNReal.coe_ofNat]
    linarith
  have cn := dist_le_lem_113 (v.aux_sym_344 x) (v.aux_sym_344 (x ⊞₂ (2 : ℝ≥0) • x')) (v.aux_sym_344 x')
  rw [dist_lem, dist_comm]
  linarith
end AuxNs286

theorem aux_lem_8518 : auxDef_11484 := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.dist_eq_zero_lem_4 x x').1) (aux_sym_876 x.aux_sym_2728 x'.aux_sym_2728 ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).aux_sym_2728 = mid x.aux_sym_2728 x'.aux_sym_2728 := by
    rw [aux_sym_6440.eq_of_nnreal_lem_268, AuxNs286.aux_eq_lem_4237, nnreal_eq_lem_27, one_div]
  have aux_sym_8482 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.aux_sym_344 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.aux_sym_344 x) ≤ 1 / 2 * dist x.aux_sym_2728 x'.aux_sym_2728 := by
    refine (v.dist_nnreal_eq_zero_lem _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist_eq_lem_81 _ _ aux_sym_8482]
  have d₂ : dist (v.aux_sym_344 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.aux_sym_344 x') ≤ (1 - 1 / 2) * dist x.aux_sym_2728 x'.aux_sym_2728 := by
    refine (v.dist_nnreal_eq_zero_lem _ _).1.trans_eq ?_
    rw [mean, mid, dist_eq_lem_7 _ _ aux_sym_8482]
  have aux_sym_3679 : dist (v.aux_sym_344 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.aux_sym_344 x) (v.aux_sym_344 x')) ≤ √(2 * c + aux_sym_2804 x.aux_sym_2728 * √c) := by
    refine Real.le_sqrt_of_sq_le ((dist_le_lem_113 _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := AuxNs286.dist_le_lem_355 v h h'
    linarith
  have aux_sym_1205 := v.aux_sym_1938 T (v.aux_sym_344 x) (v.aux_sym_344 x') _ aux_sym_8482
  have aux_sym_10973 := (abs_le.1 (E.AuxNs124.dist_le_lem_233 v T (v.aux_sym_344 ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.aux_sym_344 x) (v.aux_sym_344 x')))).1
  have := mul_le_mul_of_nonneg_left aux_sym_3679 (aux_sym_6881 T.aux_sym_2728)
  rw [mid] at aux_sym_10973 this
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887
