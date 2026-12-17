module

public import Proofs.Measure.MeasureFilterDistDefs2
public import Proofs.Measure.MeasureInnerProdTendstoLe2

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10020.AuxNs3948
open AuxNs355

section Metric
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X]

theorem eq_zero_of_nnreal_lem (a : ℝ≥0) : a • (0 : X) = 0 := by
  simpa [aux_sym_10020.zero_smul'] using smul_smul a (0 : ℝ≥0) (0 : X)

theorem aux_sym_6881 (x : X) : 0 ≤ aux_sym_2804 x := dist_nonneg

theorem aux_eq_zero_lem_2150 : aux_sym_2804 (0 : X) = 0 := dist_self _

theorem aux_eq_lem_14871 (a : ℝ≥0) (x : X) : aux_sym_2804 (a • x) = a * aux_sym_2804 x := by
  simpa only [aux_sym_10020.aux_sym_2804, aux_sym_4249.aux_sym_10020.AuxNs3948.eq_zero_of_nnreal_lem] using aux_sym_10020.aux_sym_9889 a x (0 : X)

theorem aux_sym_876 (x y : X) : aux_sym_6129 x y = aux_sym_6129 y x := by
  simp [aux_sym_10020.aux_sym_6129, dist_comm, add_comm]

theorem aux_sym_2604 (x : X) : aux_sym_6129 x x = aux_sym_2804 x ^ 2 := by
  simp [aux_sym_10020.aux_sym_6129]

theorem aux_eq_zero_lem_235 (x : X) : aux_sym_6129 x 0 = 0 := by
  simp [aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_2804]

theorem aux_eq_zero_lem_1076 (x : X) : aux_sym_6129 0 x = 0 := by
  rw [aux_sym_876, aux_eq_zero_lem_235]

theorem dist_lem (x y : X) : dist x y ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 - 2 * aux_sym_6129 x y := by
  unfold aux_sym_10020.aux_sym_6129
  ring

theorem aux_eq_lem_10541 {x y : X} (h : aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 ≤ 2 * aux_sym_6129 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [dist_lem x y, dist_nonneg (x := x) (y := y)])

theorem continuous_lem_7 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, x⟩ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => (dist_triangle _ (p.1 • x) _).trans_eq
    (by rw [aux_sym_10020.aux_sym_9889, aux_sym_10020.dist_nnreal_fld])) ?_
  exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

theorem eq_of_nnreal_lem_378 (a : ℝ≥0) (x y : X) : aux_sym_6129 (a • x) (a • y) = a ^ 2 * aux_sym_6129 x y := by
  unfold aux_sym_10020.aux_sym_6129
  rw [aux_eq_lem_14871, aux_eq_lem_14871, aux_sym_10020.aux_sym_9889]
  ring

end Metric

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem aux_eq_lem_12994 (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • aux_sym_3431 x y t = aux_sym_3431 (a • x) (a • y) t := by
  apply eq_of_dist_lem_12 ht <;>
    simp [aux_sym_10020.aux_sym_9889, dist_eq_lem_81 x y ht, dist_eq_lem_7 x y ht, mul_left_comm]

theorem eq_of_nnreal_lem_254 (x : X) {a b c : ℝ≥0} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hc : (c : ℝ) = (1 - t) * a + t * b) :
    aux_sym_3431 (a • x) (b • x) t = c • x := by
  symm
  apply eq_of_dist_lem_12 ht <;> rw [aux_sym_10020.dist_nnreal_fld, aux_sym_10020.dist_nnreal_fld, hc] <;> apply le_of_eq
  · rw [show (a : ℝ) - ((1 - t) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [show (1 - t) * (a : ℝ) + t * b - b = (1 - t) * (a - b) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    ring

theorem eq_of_nnreal_lem_538 (x : X) {t : ℝ≥0} (ht : t ≤ 1) : aux_sym_3431 0 x t = t • x := by
  simpa [aux_sym_10020.zero_smul'] using
    eq_of_nnreal_lem_254 x (a := 0) (b := 1) (c := t) ⟨t.2, by exact_mod_cast ht⟩ (by simp)

theorem le_of_nnreal_lem_178 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : a * aux_sym_6129 x y ≤ aux_sym_6129 (a • x) y := by
  have aux_sym_7077 := dist_le_lem_306 (0 : X) x y (t := a) ⟨a.2, by exact_mod_cast ha⟩
  rw [eq_of_nnreal_lem_538 x ha, dist_comm y (a • x), dist_comm y x, dist_comm 0 x] at aux_sym_7077
  rw [aux_sym_10020.aux_sym_6129, aux_sym_10020.aux_sym_6129, aux_eq_lem_14871]
  unfold aux_sym_10020.aux_sym_2804
  nlinarith

theorem eq_of_nnreal_lem_423 {a : ℝ≥0} (ha : a ≤ 1) (x y : X) : aux_sym_6129 (a • x) y = a * aux_sym_6129 x y := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [aux_sym_10020.zero_smul', aux_eq_zero_lem_1076]
  have h := le_of_nnreal_lem_178 ha y (a • x)
  rw [eq_of_nnreal_lem_378, aux_sym_876 y, aux_sym_876 y] at h
  have : (0 : ℝ) < a := by positivity
  nlinarith [le_of_nnreal_lem_178 ha x y]

theorem aux_sym_1725 (a : ℝ≥0) (x y : X) : aux_sym_6129 (a • x) y = a * aux_sym_6129 x y := by
  rcases le_total a 1 with h | h
  · exact eq_of_nnreal_lem_423 h x y
  have e := eq_of_nnreal_lem_423 (inv_le_one_of_one_le₀ h) (a • x) y
  have ha : a ≠ 0 := (zero_lt_one.trans_le h).ne'
  rw [smul_smul, inv_mul_cancel₀ ha, one_smul, NNReal.coe_inv] at e
  rw [e, mul_inv_cancel_left₀ (by exact_mod_cast ha)]

theorem eq_of_nnreal_lem_359 (a : ℝ≥0) (x y : X) : aux_sym_6129 x (a • y) = a * aux_sym_6129 x y := by
  rw [aux_sym_876, aux_sym_1725, aux_sym_876]

theorem aux_sym_3973 (a b : ℝ≥0) (x y : X) : aux_sym_6129 (a • x) (b • y) = a * b * aux_sym_6129 x y := by
  rw [aux_sym_1725, eq_of_nnreal_lem_359, mul_assoc]

theorem aux_le_lem_9687 {d C : ℝ} (h : ∀ T : ℝ≥0, T * d ≤ C) : d ≤ 0 := by
  by_contra! hd
  have := h ⟨(|C| + 1) / d, by positivity⟩
  change (|C| + 1) / d * d ≤ C at this
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith [le_abs_self C]

theorem aux_lem_5031 (z : X) : auxDef_7301 (aux_sym_6129 z) := by
  intro x y t ht
  have key : ∀ T : ℝ≥0, T * ((1 - t) * aux_sym_6129 z x + t * aux_sym_6129 z y - aux_sym_6129 z (aux_sym_3431 x y t)) ≤
      ((1 - t) * aux_sym_2804 x ^ 2 + t * aux_sym_2804 y ^ 2 - t * (1 - t) * dist x y ^ 2
        - aux_sym_2804 (aux_sym_3431 x y t) ^ 2) / 2 := fun T => by
    have aux_sym_7077 := dist_le_lem_306 x y (T • z) ht
    simp only [dist_lem (T • z), aux_sym_1725] at aux_sym_7077
    linarith
  linarith [aux_le_lem_9687 key]

theorem aux_lem_2322 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    aux_sym_2804 (aux_sym_3431 x y t) ^ 2 =
      (1 - t) ^ 2 * aux_sym_2804 x ^ 2 + t ^ 2 * aux_sym_2804 y ^ 2 + 2 * t * (1 - t) * aux_sym_6129 x y := by
  have aux_sym_10764 := dist_le_lem_306 x y (0 : X) ht
  simp only [dist_comm (0 : X), ← aux_sym_10020.aux_sym_2804.eq_1, dist_lem x y] at aux_sym_10764
  have hp := aux_lem_5031 (aux_sym_3431 x y t) x y t ht
  have hx := mul_le_mul_of_nonneg_left (aux_lem_5031 x x y t ht) (sub_nonneg.2 ht.2)
  have hy := mul_le_mul_of_nonneg_left (aux_lem_5031 y x y t ht) ht.1
  rw [aux_sym_2604] at hp hx hy
  rw [aux_sym_876 y x] at hy
  rw [aux_sym_876 (aux_sym_3431 x y t) x, aux_sym_876 (aux_sym_3431 x y t) y] at hp
  apply le_antisymm <;> nlinarith

end aux_sym_4249.aux_sym_10020.AuxNs3948
