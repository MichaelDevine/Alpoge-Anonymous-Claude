module

public import Proofs.Measure.MeasureTendstoEventually9
import Proofs.General.NnrealEq4

@[expose] public section

open Filter Topology
open scoped NNReal
namespace aux_sym_4249.aux_sym_1256.AuxNs5046
open aux_sym_10020 AuxNs355
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' : X} {x : ℕ → X}

theorem aux_lem_9805 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, aux_sym_5591 n n' (x i)) : aux_sym_5591 n n' (auxDef_2712 x k) := by
  induction k with
  | zero => exact aux_lem_28813 n n'
  | succ k ih => exact aux_sym_5591.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem aux_eq_zero_lem_217 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, aux_sym_5591 n n' (x i)) (h0 : ∀ i < k, aux_sym_6129 n (x i) = 0) :
    aux_sym_6129 n (auxDef_2712 x k) = 0 := by
  induction k with
  | zero => exact aux_eq_zero_lem_235 n
  | succ k ih =>
    rw [auxDef_2712, aux_sym_5591.aux_eq_lem_12972 o (aux_lem_9805 o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) fun i hi => h0 i (by omega), h0 k (by omega), add_zero]

theorem aux_eq_lem_13112 {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, aux_sym_2804 (x i) = r)
    (h : ∀ i k, i < k → aux_sym_5591 (x k) (x' k) (x i) ∧ aux_sym_6129 (x k) (x i) = 0) (k : ℕ) : aux_sym_2804 (auxDef_2712 x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [auxDef_2712]
  | succ k ih =>
    rw [auxDef_2712, aux_eq_lem_15214, ih, hr, aux_sym_876,
      aux_eq_zero_lem_217 (o k) (fun i hi => (h i k hi).1) fun i hi => (h i k hi).2]
    push_cast
    ring

theorem nnreal_eq_lem_42 (o : n ⊞₂ n' = 0) (h : ∀ i, aux_sym_5591 n n' (x i)) (k : ℕ) :
    auxDef_2712 (fun i => x i ⊞₂ n) k = auxDef_2712 x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [auxDef_2712]
  | succ k ih =>
    have aux_sym_4773 := aux_lem_9805 o fun i (_ : i < k) => h i
    rw [auxDef_2712, auxDef_2712, ih, aux_sym_5591.aux_eq_lem_10110 (aux_lem_20007 o k) o (aux_sym_4773.aux_lem_238 k) ((h k).aux_lem_238 k) aux_sym_4773 (h k)
      ((aux_lem_7677 o).smul k), Nat.cast_succ, ← aux_sym_2792, one_smul]

theorem eq_of_nnreal_lem_415 (c : ℝ≥0) (x : ℕ → X) (k : ℕ) : auxDef_12919 (fun i => c • x i) k = c • auxDef_12919 x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [auxDef_12919, auxDef_12919, ih, aux_sym_10020.aux_eq_lem_12994 _ _ _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩]

theorem tendsto_nhds_of_nnreal_lem_13 (o : n ⊞₂ n' = 0) (h : ∀ i, aux_sym_5591 n n' (x i)) {C : ℝ}
    (hC : ∀ k, aux_sym_2804 (auxDef_2712 x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (auxDef_12919 fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have mean : ∀ k, auxDef_12919 (fun i => x i ⊞₂ n) k = n ⊞₂ auxDef_12919 x k := fun k => by
    rw [nnreal_eq_lem_61, nnreal_eq_lem_61, ← aux_eq_lem_14868, ← aux_eq_lem_14868, nnreal_eq_lem_42 o h, aux_sym_7451, aux_sym_7494, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (by positivity), one_smul]
  have aux_sym_10202 : ∀ k, aux_sym_2804 (auxDef_12919 x k) = √(C * (1 / (k + 1))) := fun k => by
    have := hC (k + 1)
    rw [nnreal_eq_lem_19, aux_eq_lem_14871] at this
    push_cast at this
    refine ((Real.sqrt_eq_iff_eq_sq ?_ (aux_sym_6881 _)).2 ?_).symm
    · have : 0 ≤ C := by simpa using (sq_nonneg _).trans_eq (hC 1)
      positivity
    · field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have lim : Tendsto (auxDef_12919 fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [mean, dist_comm _ n, dist_eq_lem_127, aux_sym_10202]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  simp only [funext (eq_of_nnreal_lem_415 c _)]
  exact (aux_sym_10020.continuous_lem_7.tendsto (c, n)).comp (tendsto_const_nhds.prodMk_nhds lim)

end aux_sym_4249.aux_sym_1256.AuxNs5046
