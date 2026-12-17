module

public import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

theorem finset_sum_lem_11 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i =
      ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have h : m ≤ m + N := by omega
  rw [show m + ((N + 1 : ℕ) : ℤ) = m + N + 1 by push_cast; ring,
    ← Finset.insert_Ioc_right_eq_Ioc_add_one h, Finset.sum_insert (by simp), add_comm]

theorem finset_sum_eq_lem_33 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [finset_sum_lem_11, ih]; push_cast; ring_nf

theorem integral_finset_le_of_measure_lem {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (aux_sym_10973 : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ
    rw [show ((m : ℝ) + ((N + 1 : ℕ) : ℝ)) * δ = a + δ by push_cast; ring, finset_sum_lem_11,
      show ((m + N + 1 : ℤ) : ℝ) * δ = a + δ by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have hs : |(∫ t in a..a + δ, g t) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      rw [show (∫ t in a..a + δ, g t) - δ * g (a + δ) = ∫ t in a..a + δ, (g t - g (a + δ)) by
        simp [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const]]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => g t - g (a + δ))
        (C := φ * (h a - h (a + δ)) + ε) fun t ht => ?_).trans_eq ?_
      · rw [Set.uIoc_of_le (by linarith)] at ht
        exact (aux_sym_10973 t _ ht.2).trans (by gcongr; exact anti ht.1.le)
      · simp [abs_of_pos hδ, mul_comm]
    refine (le_of_eq ?_).trans (((abs_add_le _ _).trans (add_le_add ih hs)).trans_eq ?_)
    · ring_nf
    · push_cast; ring

namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

private theorem aux_le_lem_6314 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ δ * ⌈a / δ⌉ :=
  (div_le_iff₀' hδ).1 (Int.le_ceil _)

private theorem aux_lt_lem_551 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : δ * ⌈a / δ⌉ < a + δ :=
  (lt_div_iff₀' hδ).1 (by rw [add_div, div_self hδ.ne']; exact Int.ceil_lt_add_one _)

theorem AuxNs381.mono {x : aux_sym_6440 L} {R R' : ℝ} (h : AuxNs381 x R) (le : R ≤ R') : AuxNs381 x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem AuxNs381.smul {x : aux_sym_6440 L} {R : ℝ} (h : AuxNs381 x R) (ξ : ℝ≥0) : AuxNs381 (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [aux_sym_8603] <;> simp_all [not_le.2]
  have hp : (0 : ℝ) < ξ := by positivity
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [aux_sym_10291 hξ]
  · exact h.low _ (by rw [div_le_iff₀ hp]; linarith)
  · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hp]; linarith)

theorem AuxNs381.aux_eq_lem_10710 {x : aux_sym_6440 L} {R : ℝ≥0} (h : AuxNs381 x R) : x.aux_decl_133 R = x := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_7525]
  split_ifs with h1 h2
  · exact (h.low a h1).symm
  · rfl
  · exact (h.high a (not_le.1 h2)).symm

theorem AuxNs381.aux_sym_9458 {x : aux_sym_6440 L} {R : ℝ} (h : AuxNs381 x R) (hR : 0 ≤ R) (hm : aux_sym_127 L ≤ 1) :
    aux_sym_2804 x ≤ R := by
  nlinarith [aux_sym_6881 x, aux_le_lem_8212 (h.low _ le_rfl) h.high,
    mul_le_of_le_one_right (sq_nonneg R) hm]

theorem aux_le_lem_3295 (x : aux_sym_6440 L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (x.aux_decl_82 δ 0 hδ).step a ≤ x.step a := by
  rw [aux_eq_lem_12189, zero_add, sub_zero]
  exact x.anti (aux_le_lem_6314 hδ a)

theorem AuxNs381.aux_decl_82 {x : aux_sym_6440 L} {R δ : ℝ} (h : AuxNs381 x R) (hδ : 0 < δ) :
    AuxNs381 (x.aux_decl_82 δ 0 hδ) (R + δ) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [aux_eq_lem_12189, zero_add, sub_zero]
  · exact h.low _ (by linarith [aux_lt_lem_551 hδ a])
  · exact h.high _ (by linarith [aux_le_lem_6314 hδ a])

theorem AuxNs381.aux_lem_13000 {x : aux_sym_6440 L} {R δ : ℝ} (h : AuxNs381 x R) (hδ : 0 < δ) :
    (range (x.aux_decl_82 δ 0 hδ).step).Finite := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + δ) / δ)
  rw [div_le_iff₀' hδ] at hK
  refine ((Set.finite_Icc (-(K : ℤ)) K).image fun k : ℤ => x.step (δ * k)).subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [aux_eq_lem_12189, zero_add, sub_zero]
  set k := ⌈a / δ⌉
  rcases le_total k (-K) with h1 | h1
  · have : (k : ℝ) ≤ -K := by exact_mod_cast h1
    exact ⟨-K, by simp, by dsimp only; rw [h.low, h.low] <;> push_cast <;> nlinarith⟩
  rcases le_total (K : ℤ) k with h2 | h2
  · have : (K : ℝ) ≤ k := by exact_mod_cast h2
    exact ⟨K, by simp, by dsimp only; rw [h.high, h.high] <;> push_cast <;> nlinarith⟩
  exact ⟨k, ⟨h1, h2⟩, rfl⟩

theorem AuxNs381.integral_finset_eq_lem_4 {x : aux_sym_6440 L} {R δ : ℝ} (h : AuxNs381 x R) (hδ : 0 < δ) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.aux_decl_82 δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have hr := h.aux_decl_82 hδ
  rw [integral_finset_eq_lem_2 hδ (r := K) (fun a => ?_) (fun a ha => ?_) (fun a ha => ?_)]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [aux_eq_lem_12189, zero_add, sub_zero, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, mul_comm]
  · simp only [aux_eq_lem_12189, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hr.low a (by linarith), h₁]
  · rw [hr.high a (by linarith), h₀]

theorem AuxNs381.integral_finset_le_lem_6 {x : aux_sym_6440 L} {R φ ε δ : ℝ} (h : AuxNs381 x R)
    (fin : (range x.step).Finite) (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0)
    (aux_sym_10973 : ∀ a b, a ≤ b →
      |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * aux_sym_127 L + 2 * K * ε) := by
  have h_step_42362 : 0 ≤ (K : ℝ) * δ := by positivity
  have H := integral_finset_le_of_measure_lem hδ hφ
    (fun a b => (integrable_lem_55 fin χ h₀ h₁).intervalIntegrable)
    (fun a b hab => aux_sym_5520 (x.anti hab)) aux_sym_10973 (-(K : ℤ)) (2 * K)
  push_cast at H
  rw [show -(K : ℤ) + 2 * K = K by ring, show -(K : ℝ) + 2 * K = K by ring] at H
  have hI : ∫ a in (-(K : ℝ) * δ)..(K * δ), χ (x.step a) = ∫ a, χ (x.step a) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_
    rcases le_or_gt a (-(K : ℝ) * δ) with h' | h'
    · rw [h.low a (by linarith), h₁]
    · rw [h.high a (by by_contra c; exact ha ⟨h', by linarith⟩), h₀]
  rw [hI, h.low _ (by linarith)] at H
  refine H.trans ?_
  unfold aux_sym_127
  gcongr
  exact sub_le_self _ (aux_sym_10201 _)

theorem dist_eq_lem_42 (hm : aux_sym_127 L = 1) (x : aux_sym_6440 L) (c : ℝ) : dist (x.aux_sym_366 c) x = |c| := by
  have hsq : dist (x.aux_sym_366 c) x ^ 2 = c ^ 2 := by
    rw [aux_sym_4449, aux_eq_lem_12989, aux_eq_lem_8437, Measure.map_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [integral_const, aux_eq_lem_8542, hm]
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq_eq_abs]

theorem dist_le_lem_339 (hm : aux_sym_127 L = 1) (x y : aux_sym_6440 L) : |x.aux_sym_181 - y.aux_sym_181| ≤ dist x y := by
  have : IsProbabilityMeasure (aux_decl_825 x y) := ⟨by
    simpa [hm, measureReal_def, ENNReal.toReal_eq_one_iff] using aux_eq_lem_11026 x y⟩
  have hf : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (aux_decl_825 x y) := (aux_lem_11108 x y).sub (aux_lem_1879 x y)
  have aux_sym_6589 := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => p.1 - p.2) (aux_decl_825 x y)
  rw [ProbabilityTheory.variance_eq_sub hf] at aux_sym_6589
  rw [← Real.sqrt_sq dist_nonneg, aux_sym_4449, integral_eq_lem_109 x y, integral_eq_lem_87 x y,
    ← integral_sub (integrable_lem_87 x y) (integrable_lem_50 x y)]
  refine Real.abs_le_sqrt ?_
  simp only [Pi.pow_apply] at aux_sym_6589
  linarith

theorem dist_le_lem_362 (hm : aux_sym_127 L = 1) (x y : aux_sym_6440 L) : dist x.aux_sym_2728 y.aux_sym_2728 ≤ 2 * dist x y := by
  have e : y.aux_sym_2728 = (y.aux_sym_366 (-x.aux_sym_181)).aux_sym_366 (x.aux_sym_181 - y.aux_sym_181) := by
    rw [aux_eq_lem_752, aux_sym_6440.aux_sym_2728]; ring_nf
  calc dist x.aux_sym_2728 y.aux_sym_2728 ≤ dist x.aux_sym_2728 (y.aux_sym_366 (-x.aux_sym_181)) + dist (y.aux_sym_366 (-x.aux_sym_181)) y.aux_sym_2728 :=
        dist_triangle _ _ _
    _ = dist x y + |x.aux_sym_181 - y.aux_sym_181| := by
        rw [aux_sym_6440.aux_sym_2728, dist_eq_lem_94, e, dist_comm (y.aux_sym_366 (-x.aux_sym_181)), dist_eq_lem_42 hm]
    _ ≤ 2 * dist x y := by linarith [dist_le_lem_339 hm x y]

end aux_sym_6440
end aux_sym_4249
