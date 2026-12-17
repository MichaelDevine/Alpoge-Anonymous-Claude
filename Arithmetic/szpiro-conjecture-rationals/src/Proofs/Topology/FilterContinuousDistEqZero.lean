module

public import Proofs.Measure.MeasureFilterDistDefs2
public import Proofs.Measure.MeasureInnerProdTendstoLe

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10020.AuxNs3948
open AuxNs355

section Metric
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X]

theorem eq_zero_of_nnreal_lem (a : ℝ≥0) : a • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]

theorem aux_sym_6881 (x : X) : 0 ≤ aux_sym_2804 x := dist_nonneg

theorem aux_eq_zero_lem_2150 : aux_sym_2804 (0 : X) = 0 := dist_self _

theorem aux_eq_lem_14871 (a : ℝ≥0) (x : X) : aux_sym_2804 (a • x) = a * aux_sym_2804 x := by
  rw [aux_sym_2804, aux_sym_2804, ← aux_sym_9889, eq_zero_of_nnreal_lem]

theorem aux_sym_876 (x y : X) : aux_sym_6129 x y = aux_sym_6129 y x := by rw [aux_sym_6129, aux_sym_6129, dist_comm, add_comm]

theorem aux_sym_2604 (x : X) : aux_sym_6129 x x = aux_sym_2804 x ^ 2 := by simp [aux_sym_6129]

theorem aux_eq_zero_lem_235 (x : X) : aux_sym_6129 x 0 = 0 := by simp [aux_sym_6129, aux_sym_2804]

theorem aux_eq_zero_lem_1076 (x : X) : aux_sym_6129 0 x = 0 := by rw [aux_sym_876, aux_eq_zero_lem_235]

theorem dist_lem (x y : X) : dist x y ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 - 2 * aux_sym_6129 x y := by rw [aux_sym_6129]; ring

theorem aux_eq_lem_10541 {x y : X} (h : aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 ≤ 2 * aux_sym_6129 x y) : x = y := by
  have h₁ : dist x y ^ 2 ≤ 0 := by rw [dist_lem]; linarith
  exact eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _)))

theorem continuous_lem_7 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 :=
    fun q => by
      rw [← aux_sym_9889, ← dist_nnreal_fld]
      exact dist_triangle _ _ _
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  have hc : Continuous fun q : ℝ≥0 × X => q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * dist p.2 0 := by fun_prop
  simpa using hc.tendsto p

theorem eq_of_nnreal_lem_378 (a : ℝ≥0) (x y : X) : aux_sym_6129 (a • x) (a • y) = a ^ 2 * aux_sym_6129 x y := by
  rw [aux_sym_6129, aux_sym_6129, aux_eq_lem_14871, aux_eq_lem_14871, aux_sym_9889]; ring

end Metric

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem aux_eq_lem_12994 (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • aux_sym_3431 x y t = aux_sym_3431 (a • x) (a • y) t := by
  refine eq_of_dist_lem_12 ht (le_of_eq ?_) (le_of_eq ?_)
  · rw [aux_sym_9889, aux_sym_9889, dist_eq_lem_81 x y ht]; ring
  · rw [aux_sym_9889, aux_sym_9889, dist_eq_lem_7 x y ht]; ring

theorem eq_of_nnreal_lem_254 (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hc : (c : ℝ) = (1 - t) * a + t * b) :
    aux_sym_3431 (a • x) (b • x) t = c • x := by
  refine (eq_of_dist_lem_12 ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · have : (a : ℝ) - c = t * (a - b) := by rw [hc]; ring
    rw [dist_nnreal_fld, dist_nnreal_fld, this, abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · have : (c : ℝ) - b = (1 - t) * (a - b) := by rw [hc]; ring
    rw [dist_nnreal_fld, dist_nnreal_fld, this, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), mul_assoc]

theorem eq_of_nnreal_lem_538 (x : X) {t : ℝ≥0} (ht : t ≤ 1) : aux_sym_3431 0 x t = t • x := by
  have := eq_of_nnreal_lem_254 x (a := 0) (b := 1) (c := t) (t := t) ⟨t.2, ht⟩ (by simp)
  rwa [zero_smul', one_smul] at this

theorem le_of_nnreal_lem_178 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * aux_sym_6129 x y ≤ aux_sym_6129 (a • x) y := by
  have h := dist_le_lem_306 0 x y (t := a) ⟨a.2, ha⟩
  rw [eq_of_nnreal_lem_538 x ha, dist_comm 0 x, dist_comm y, dist_comm y x] at h
  rw [aux_sym_6129, aux_sym_6129, aux_eq_lem_14871]
  simp only [aux_sym_2804]
  linarith

theorem eq_of_nnreal_lem_423 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : aux_sym_6129 (a • x) y = a * aux_sym_6129 x y := by
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | h0
  · simp [zero_smul', aux_eq_zero_lem_1076]
  refine le_antisymm (le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 h0)) (le_of_nnreal_lem_178 ha x y)
  have h := le_of_nnreal_lem_178 ha y (a • x)
  rw [eq_of_nnreal_lem_378, aux_sym_876 y, aux_sym_876 y] at h
  linarith

theorem aux_sym_1725 (a : ℝ≥0) (x y : X) : aux_sym_6129 (a • x) y = a * aux_sym_6129 x y := by
  rcases le_total a 1 with ha | ha
  · exact eq_of_nnreal_lem_423 ha x y
  have h0 : a ≠ 0 := (one_pos.trans_le ha).ne'
  have h := eq_of_nnreal_lem_423 (inv_le_one_of_one_le₀ ha) (a • x) y
  rw [← mul_smul, inv_mul_cancel₀ h0, one_smul] at h
  rw [h, NNReal.coe_inv, mul_inv_cancel_left₀ (NNReal.coe_ne_zero.2 h0)]

theorem eq_of_nnreal_lem_359 (a : ℝ≥0) (x y : X) : aux_sym_6129 x (a • y) = a * aux_sym_6129 x y := by
  rw [aux_sym_876, aux_sym_1725, aux_sym_876]

theorem aux_sym_3973 (a b : ℝ≥0) (x y : X) : aux_sym_6129 (a • x) (b • y) = a * b * aux_sym_6129 x y := by
  rw [aux_sym_1725, eq_of_nnreal_lem_359, mul_assoc]

theorem aux_le_lem_9687 {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra hd
  have hd : 0 < d := not_le.1 hd
  have h0 : 0 ≤ C := by simpa using h 0
  have h₁ : (C + 1) / d * d ≤ C := h ⟨(C + 1) / d, by positivity⟩
  rw [div_mul_cancel₀ _ hd.ne'] at h₁
  linarith

theorem aux_lem_5031 (z : X) : auxDef_7301 (aux_sym_6129 z) := fun x y t ht => by
  refine sub_nonpos.1 (aux_le_lem_9687 (C := ((1 - t) * aux_sym_2804 x ^ 2 + t * aux_sym_2804 y ^ 2 - t * (1 - t) * dist x y ^ 2
    - aux_sym_2804 (aux_sym_3431 x y t) ^ 2) / 2) fun T => ?_)
  have h := dist_le_lem_306 x y (T • z) ht
  simp only [dist_lem (T • z), aux_sym_1725] at h
  linarith

theorem aux_lem_2322 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    aux_sym_2804 (aux_sym_3431 x y t) ^ 2 = (1 - t) ^ 2 * aux_sym_2804 x ^ 2 + t ^ 2 * aux_sym_2804 y ^ 2 + 2 * t * (1 - t) * aux_sym_6129 x y := by
  have hxy := dist_lem x y
  apply le_antisymm
  · have h := dist_le_lem_306 x y 0 ht
    rw [dist_comm 0, dist_comm 0, dist_comm 0, hxy] at h
    simp only [aux_sym_2804] at h ⊢
    linarith
  · have h₁ := aux_lem_5031 x x y t ht
    have h₂ := dist_lem x (aux_sym_3431 x y t)
    rw [dist_eq_lem_81 x y ht, mul_pow, hxy] at h₂
    rw [aux_sym_2604] at h₁
    linarith

end aux_sym_4249.aux_sym_10020.AuxNs3948
