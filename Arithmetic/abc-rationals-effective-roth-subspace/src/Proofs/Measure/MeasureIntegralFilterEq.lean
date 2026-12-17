module

public import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

theorem finset_sum_lem_11 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem finset_sum_eq_lem_33 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [finset_sum_lem_11, ih]
    push_cast
    ring_nf

theorem integral_finset_le_of_measure_lem {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (aux_sym_10973 : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (aux_sym_10973 s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [finset_sum_lem_11, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

theorem AuxNs381.mono {x : aux_sym_6440 L} {R R' : ℝ} (h : AuxNs381 x R) (le : R ≤ R') : AuxNs381 x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem AuxNs381.smul {x : aux_sym_6440 L} {R : ℝ} (h : AuxNs381 x R) (ξ : ℝ≥0) : AuxNs381 (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2, NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => aux_eq_lem_12571 (by simpa using ha), fun a ha => aux_eq_lem_3421 ha⟩
  · have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [aux_sym_10291 hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)

theorem AuxNs381.aux_eq_lem_10710 {x : aux_sym_6440 L} {R : ℝ≥0} (h : AuxNs381 x R) : x.aux_decl_133 R = x := by
  ext a
  rw [aux_sym_7525]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]

theorem AuxNs381.aux_sym_9458 {x : aux_sym_6440 L} {R : ℝ} (h : AuxNs381 x R) (hR : 0 ≤ R) (hm : aux_sym_127 L ≤ 1) : aux_sym_2804 x ≤ R :=
  (sq_le_sq₀ (aux_sym_6881 x) hR).1 <| (aux_le_lem_8212 (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm

theorem aux_le_lem_3295 (x : aux_sym_6440 L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.aux_decl_82 δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem AuxNs381.aux_decl_82 {x : aux_sym_6440 L} {R δ : ℝ} (h : AuxNs381 x R) (hδ : 0 < δ) : AuxNs381 (x.aux_decl_82 δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((aux_le_lem_3295 x hδ a).trans (h.high a (by linarith)).le)

theorem AuxNs381.aux_lem_13000 {x : aux_sym_6440 L} {R δ : ℝ} (h : AuxNs381 x R) (hδ : 0 < δ) :
    (range (x.aux_decl_82 δ 0 hδ).step).Finite := by
  have := of_nnreal_lem_439 x 0 hδ (R + δ).toNNReal
  rwa [((h.aux_decl_82 hδ).mono (Real.le_coe_toNNReal _)).aux_eq_lem_10710] at this

theorem AuxNs381.integral_finset_eq_lem_4 {x : aux_sym_6440 L} {R δ : ℝ} (h : AuxNs381 x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.aux_decl_82 δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have aux_sym_7090 : ∀ i : ℤ, (x.aux_decl_82 δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [aux_eq_lem_12189, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.aux_decl_82 hδ).mono hK
  rw [integral_finset_eq_lem_2 hδ (r := K) (fun a => by rw [aux_sym_7090, aux_eq_lem_12189, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, aux_sym_7090]

theorem AuxNs381.integral_finset_le_lem_6 {x : aux_sym_6440 L} {R φ ε δ : ℝ} (h : AuxNs381 x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (aux_sym_10973 : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * aux_sym_127 L + 2 * K * ε) := by
  have int := integrable_lem_55 fin χ h₀ h₁
  have main := integral_finset_le_of_measure_lem hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => aux_sym_5520 (x.anti hab)) aux_sym_10973 (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [aux_sym_630 (x.step (-(K * δ))), aux_sym_10201 (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem dist_eq_lem_42 (hm : aux_sym_127 L = 1) (x : aux_sym_6440 L) (c : ℝ) : dist (x.aux_sym_366 c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, dist_lem, ← aux_sym_2604, ← aux_sym_2604, aux_eq_lem_2540,
    aux_eq_lem_12527, aux_eq_lem_2540, aux_eq_lem_11344, hm]
  congr 1
  ring

theorem dist_le_lem_339 (hm : aux_sym_127 L = 1) (x y : aux_sym_6440 L) : |x.aux_sym_181 - y.aux_sym_181| ≤ dist x y := by
  have h := aux_le_lem_3977 (const 1) x y
  have e : aux_sym_2804 (const 1 : aux_sym_6440 L) = 1 := by
    rw [← Real.sqrt_sq (aux_sym_6881 _), ← aux_sym_2604, aux_eq_lem_2372, aux_eq_lem_12277, hm]
    simp
  rwa [aux_eq_lem_2372, aux_eq_lem_2372, e, one_mul, one_mul, one_mul] at h

theorem dist_le_lem_362 (hm : aux_sym_127 L = 1) (x y : aux_sym_6440 L) : dist x.aux_sym_2728 y.aux_sym_2728 ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.aux_sym_2728 (y.aux_sym_366 (-x.aux_sym_181)) y.aux_sym_2728
  have h₂ : dist x.aux_sym_2728 (y.aux_sym_366 (-x.aux_sym_181)) = dist x y := dist_eq_lem_94 x y _
  have h₃ : dist (y.aux_sym_366 (-x.aux_sym_181)) y.aux_sym_2728 = |y.aux_sym_181 - x.aux_sym_181| := by
    rw [← dist_eq_lem_42 hm y.aux_sym_2728, aux_sym_2728, aux_eq_lem_752]
    congr 2
    ring
  have h₄ := dist_le_lem_339 hm y x
  rw [dist_comm] at h₄
  linarith

end aux_sym_6440
end aux_sym_4249
