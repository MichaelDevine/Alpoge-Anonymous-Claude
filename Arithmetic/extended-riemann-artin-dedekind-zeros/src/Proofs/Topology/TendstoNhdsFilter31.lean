module

public import Proofs.Measure.MeasureTendstoEventually18
import Proofs.General.NnrealEq13

@[expose] public section

open Filter Topology
open scoped NNReal
namespace aux_sym_4249.aux_sym_1256.AuxNs5046
open aux_sym_10020 AuxNs355
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' : X} {x : ℕ → X}

theorem aux_lem_9805 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, aux_sym_5591 n n' (x i)) :
    aux_sym_5591 n n' (auxDef_2712 x k) := by
  induction k with
  | zero => exact aux_lem_28813 n n'
  | succ k ih => exact aux_sym_5591.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem aux_eq_zero_lem_217 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, aux_sym_5591 n n' (x i))
    (h0 : ∀ i < k, aux_sym_6129 n (x i) = 0) : aux_sym_6129 n (auxDef_2712 x k) = 0 := by
  induction k with
  | zero => simp [auxDef_2712]
  | succ k ih =>
    rw [auxDef_2712, aux_sym_5591.aux_eq_lem_12972 o (aux_lem_9805 o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) (fun i hi => h0 i (by omega)), h0 k (by omega), add_zero]

theorem aux_eq_lem_13112 {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, aux_sym_2804 (x i) = r)
    (h : ∀ i k, i < k → aux_sym_5591 (x k) (x' k) (x i) ∧ aux_sym_6129 (x k) (x i) = 0) (k : ℕ) :
    aux_sym_2804 (auxDef_2712 x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [auxDef_2712]
  | succ k ih =>
    rw [auxDef_2712, aux_eq_lem_15214, ih, hr, aux_sym_876, aux_eq_zero_lem_217 (o k) (fun i hi => (h i k hi).1)
      fun i hi => (h i k hi).2]
    push_cast; ring

theorem nnreal_eq_lem_42 (o : n ⊞₂ n' = 0) (h : ∀ i, aux_sym_5591 n n' (x i)) (k : ℕ) :
    auxDef_2712 (fun i => x i ⊞₂ n) k = auxDef_2712 x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [auxDef_2712]
  | succ k ih =>
    have hb : aux_sym_5591 n n' (auxDef_2712 x k) := aux_lem_9805 o fun i _ => h i
    rw [auxDef_2712, auxDef_2712, ih, aux_sym_5591.aux_eq_lem_10110 (aux_lem_20007 o k) o (hb.aux_lem_238 k) ((h k).aux_lem_238 k) hb
      (h k) ((aux_lem_7677 o).smul k), Nat.cast_succ, ← aux_sym_2792, one_smul]

theorem eq_of_nnreal_lem_415 (c : ℝ≥0) (x : ℕ → X) (k : ℕ) :
    auxDef_12919 (fun i => c • x i) k = c • auxDef_12919 x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [auxDef_12919, ih, aux_sym_10020.aux_eq_lem_12994 c _ _ (t := 1 / ((k : ℝ) + 2)) ⟨by positivity,
      div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)⟩]

theorem tendsto_nhds_of_nnreal_lem_13 (o : n ⊞₂ n' = 0) (h : ∀ i, aux_sym_5591 n n' (x i)) {C : ℝ}
    (hC : ∀ k, aux_sym_2804 (auxDef_2712 x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (auxDef_12919 fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have key (k : ℕ) : dist (auxDef_12919 (fun i => x i ⊞₂ n) k) n = √(C / ((k : ℝ) + 1)) := by
    rw [nnreal_eq_lem_61, ← aux_eq_lem_14868, nnreal_eq_lem_42 o h, aux_sym_7451, smul_smul, Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), one_smul]
    nth_rw 2 [← aux_sym_3680 n]
    rw [aux_sym_5591.dist_lem_19 o ((aux_lem_9805 o fun i _ => h i).smul _) (aux_lem_28813 n n'), ← aux_sym_2804, aux_eq_lem_14871,
      ← Real.sqrt_sq (mul_nonneg (NNReal.coe_nonneg _) (aux_sym_6881 _)), mul_pow, hC]
    congr 1; push_cast; field_simp
  have hm : Tendsto (auxDef_12919 fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [key]
    have h1 : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  exact (((aux_sym_10020.continuous_lem_7.comp (continuous_const.prodMk continuous_id)).tendsto n).comp
    hm).congr fun k => (eq_of_nnreal_lem_415 c _ k).symm

end aux_sym_4249.aux_sym_1256.AuxNs5046
