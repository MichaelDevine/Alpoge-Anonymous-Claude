module

public import Proofs.Metric.DistNnreal6
import Proofs.Metric.DistNnrealLe16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem aux_le_lem_3844 {y x x' : aux_sym_6440 𝔏} (hy : y.aux_sym_181 = 0) (hx : x.aux_sym_181 = 0) (hx' : x'.aux_sym_181 = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * v.b y (v.aux_sym_344 x) + t * v.b y (v.aux_sym_344 x') - aux_sym_2804 y * √((aux_sym_3781 v x' x + aux_sym_3781 v x x') / 2) ≤
      v.b y (v.aux_sym_344 (aux_sym_3431 x x' t)) := by
  have hvol : ∀ z : aux_sym_6440 𝔏, v.aux_sym_10069 (v.aux_sym_344 z) = 0 := fun z => (v.dist_nnreal_eq_zero_lem z z).2.1
  have hmem : ∀ z : aux_sym_6440 𝔏, v.aux_sym_344 z ∈ {n ∈ v.B | v.aux_sym_10069 n = 0} := fun z => ⟨v.aux_sym_9694 z, hvol z⟩
  have hp0 : v.aux_sym_10069 (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 x') t) = 0 :=
    (v.aux_lem_15692.convex _ (hmem x) _ (hmem x') t ht).2
  have h_step_48339 : (1 - t) * v.b y (v.aux_sym_344 x) + t * v.b y (v.aux_sym_344 x') ≤ v.b y (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 x') t) :=
    v.aux_sym_1938 y _ _ t ht
  have hlip := dist_le_lem_36 v hy (hvol (aux_sym_3431 x x' t)) hp0
  have hgx : dist (v.aux_sym_344 (aux_sym_3431 x x' t)) (v.aux_sym_344 x) ≤ dist (aux_sym_3431 x x' t) x := dist_le_lem_181 v _ x
  have hgx' : dist (v.aux_sym_344 (aux_sym_3431 x x' t)) (v.aux_sym_344 x') ≤ dist (aux_sym_3431 x x' t) x' := dist_le_lem_181 v _ x'
  have aux_sym_9449 : 0 ≤ t := ht.1
  have aux_sym_799 : t ≤ 1 := ht.2
  have h1 : dist x (aux_sym_3431 x x' t) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := dist_le_lem_306 x x' x ht
    rw [dist_self] at h
    nlinarith [h]
  have h2 : dist x' (aux_sym_3431 x x' t) ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := dist_le_lem_306 x x' x' ht
    rw [dist_self, dist_comm x' x] at h
    nlinarith [h]
  have h_step_50534 : dist (v.aux_sym_344 (aux_sym_3431 x x' t)) (v.aux_sym_344 x) ^ 2 ≤ t ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx 2
    rw [dist_comm (aux_sym_3431 x x' t) x] at h
    linarith
  have h_step_49918 : dist (v.aux_sym_344 (aux_sym_3431 x x' t)) (v.aux_sym_344 x') ^ 2 ≤ (1 - t) ^ 2 * dist x x' ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hgx' 2
    rw [dist_comm (aux_sym_3431 x x' t) x'] at h
    linarith
  have aux_sym_7077 := dist_le_lem_306 (v.aux_sym_344 x) (v.aux_sym_344 x') (v.aux_sym_344 (aux_sym_3431 x x' t)) ht
  have h_step_1592 := aux_decl_445 v hx hx'
  have he := aux_le_lem_10636 v hx' hx
  have aux_sym_7719 := aux_le_lem_10636 v hx hx'
  have h_step_36891 : 0 ≤ t * (1 - t) := mul_nonneg aux_sym_9449 (sub_nonneg.2 aux_sym_799)
  have hA : dist (v.aux_sym_344 (aux_sym_3431 x x' t)) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 x') t) ^ 2 ≤
      t * (1 - t) * (dist x x' ^ 2 - dist (v.aux_sym_344 x) (v.aux_sym_344 x') ^ 2) := by
    nlinarith [aux_sym_7077, mul_le_mul_of_nonneg_left h_step_50534 (sub_nonneg.2 aux_sym_799), mul_le_mul_of_nonneg_left h_step_49918 aux_sym_9449]
  have hB : t * (1 - t) * (dist x x' ^ 2 - dist (v.aux_sym_344 x) (v.aux_sym_344 x') ^ 2) ≤
      t * (1 - t) * (2 * (aux_sym_3781 v x' x + aux_sym_3781 v x x')) :=
    mul_le_mul_of_nonneg_left (by linarith) h_step_36891
  have hC : t * (1 - t) * (2 * (aux_sym_3781 v x' x + aux_sym_3781 v x x')) ≤ (aux_sym_3781 v x' x + aux_sym_3781 v x x') / 2 := by
    nlinarith [mul_nonneg (add_nonneg he aux_sym_7719) (sq_nonneg (t - 1 / 2))]
  have hd : dist (v.aux_sym_344 (aux_sym_3431 x x' t)) (aux_sym_3431 (v.aux_sym_344 x) (v.aux_sym_344 x') t) ≤
      √((aux_sym_3781 v x' x + aux_sym_3781 v x x') / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hy0 : 0 ≤ aux_sym_2804 y := by unfold aux_sym_10020.aux_sym_2804; exact dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hd hy0
  linarith [(abs_le.1 hlip).1, h_step_48339, h3]

theorem le_of_nnreal_lem_52 {y x : aux_sym_6440 𝔏} (hy : y.aux_sym_181 = 0) (hx : x.aux_sym_181 = 0) {t : ℝ≥0} (ht : t ≤ 1) :
    (t : ℝ) * v.b y (v.aux_sym_344 x) ≤ v.b y (v.aux_sym_344 (t • x)) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2, by exact_mod_cast ht⟩
  have key := aux_le_lem_3844 v hy aux_sym_6440.aux_sym_8397 hx ht'
  have h_step_39632 : aux_sym_3431 (0 : aux_sym_6440 𝔏) x (t : ℝ) = t • x := by
    rw [aux_eq_lem_15348 _ _ ht']
    simp
  have aux_sym_1538 : aux_sym_3781 v x 0 = 0 := by
    unfold aux_sym_3781
    rw [v.aux_lem_1131, v.aux_eq_zero_lem_492]
    simp [aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_2804]
  have aux_sym_5488 : aux_sym_3781 v 0 x = 0 := by
    unfold aux_sym_3781
    rw [aux_eq_zero_lem_252]
    simp [aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_2804, dist_comm (0 : aux_sym_6440 𝔏) x]
  have h_step_27073 : v.b y (v.aux_sym_344 0) = 0 := by rw [v.aux_lem_1131, v.aux_eq_zero_lem_492]
  rw [h_step_39632, aux_sym_1538, aux_sym_5488, h_step_27073] at key
  simpa using key

end aux_sym_9833
