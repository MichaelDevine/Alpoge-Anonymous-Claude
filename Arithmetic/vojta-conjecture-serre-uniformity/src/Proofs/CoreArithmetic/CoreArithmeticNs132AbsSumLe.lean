module

public import Proofs.ConvexMeasure.CoreArithmeticNs3408IntegralEq332

@[expose] public section

open Finset Real
noncomputable section
namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs132
open LiouvilleMeasureExtraction LiouvilleMeasureExtraction.CoreArithmeticNs3408
variable {V : Type} [Fintype V] [Nonempty V]

private theorem abs_sum_le_lem_48 (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem abs_sum_le_lem_90 (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n) (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi (le_of_not_ge hij)
  have h1 := abs_sum_le_lem_48 g (Nat.zero_le i)
  have h2 := abs_sum_le_lem_48 g hij
  have h3 := abs_sum_le_lem_48 g hj
  have h4 := abs_sub_le (g i) (g 0) (g j)
  rw [hn] at h3
  rw [abs_sub_comm] at h2
  rw [sum_range_zero] at h1
  linarith

def CoreArithmeticNs2236 (y : V → EuclideanPlaneR2) (θ : ℝ) (p : EuclideanPlaneR2) : Prop := p ∈ Set.range y ∧ ∀ v, coreArithmeticDef_940 θ (y v) ≤ coreArithmeticDef_940 θ p

omit [Fintype V] [Nonempty V] in
theorem CoreArithmeticNs2236.le {y : V → EuclideanPlaneR2} {θ θ' : ℝ} {p q : EuclideanPlaneR2} (hp : CoreArithmeticNs2236 y θ p) (hq : CoreArithmeticNs2236 y θ' q) :
    coreArithmeticDef_940 θ q ≤ coreArithmeticDef_940 θ p := by
  obtain ⟨⟨v, rfl⟩, -⟩ := hq
  exact hp.2 v

theorem CoreArithmeticNs2236.convex_measure_eq_lem_82 {y : V → EuclideanPlaneR2} {θ : ℝ} {p : EuclideanPlaneR2} (hp : CoreArithmeticNs2236 y θ p) : coreArithmeticDef_100 (Set.range y) θ = coreArithmeticDef_940 θ p :=
  le_antisymm (tensor_liouville_le_lem_92 hp.2) (tensor_liouville_le_lem_12 (tensor_liouville_le_lem_4 y) hp.1 θ)

theorem matrix_linear_eventually_of_zmod_lem (y : V → EuclideanPlaneR2) : ∃ P : ℝ → EuclideanPlaneR2, (∀ θ, CoreArithmeticNs2236 y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose pick h_mem_hyp_3572 using fun g : EuclideanPlaneR2 → ℝ => Finite.exists_max fun v => g (y v)
  refine ⟨fun θ => y (pick (coreArithmeticDef_940 θ)), fun θ => ⟨⟨_, rfl⟩, h_mem_hyp_3572 _⟩, ?_⟩
  have : coreArithmeticDef_940 (2 * π) = coreArithmeticDef_940 0 := by
    funext p
    simp [coreArithmeticDef_940]
  simp only [this]

private theorem core_arithmetic_eq_lem_5768 (φ a b : ℝ) (e : EuclideanPlaneR2) :
    sin (b - a) * coreArithmeticDef_940 φ e = sin (b - φ) * coreArithmeticDef_940 a e - sin (a - φ) * coreArithmeticDef_940 b e := by
  simp only [coreArithmeticDef_940, sin_sub]
  ring

omit [Fintype V] [Nonempty V] in
theorem CoreArithmeticNs2236.norm_sum_le_lem {y : V → EuclideanPlaneR2} {φ a b : ℝ} {p q : EuclideanPlaneR2} (hp : CoreArithmeticNs2236 y a p) (hq : CoreArithmeticNs2236 y b q) (ha : φ ≤ a) (hab : a < b)
    (hb : b ≤ φ + π) : coreArithmeticDef_940 φ q ≤ coreArithmeticDef_940 φ p := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hp.le hq
  have hpos : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : coreArithmeticDef_940 a (q - p) ≤ 0 := by rw [tensor_liouville_eq_lem_486]; linarith [hp.le hq]
  have h4 : 0 ≤ coreArithmeticDef_940 b (q - p) := by rw [tensor_liouville_eq_lem_486]; linarith [hq.le hp]
  have h5 : sin (b - a) * coreArithmeticDef_940 φ (q - p) ≤ 0 := by
    rw [core_arithmetic_eq_lem_5768]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h3, mul_nonneg h2 h4]
  have core_arithmetic_eq_lem_23628 := nonpos_of_mul_nonpos_right h5 hpos
  rw [tensor_liouville_eq_lem_486] at core_arithmetic_eq_lem_23628
  linarith

private def tac_step_30 (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem abs_le_lem_1926 {y : V → EuclideanPlaneR2} {P : ℝ → EuclideanPlaneR2} (hP : ∀ θ, CoreArithmeticNs2236 y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |coreArithmeticDef_940 φ (P b) - coreArithmeticDef_940 φ (P a)| ≤
      tac_step_30 (fun θ => coreArithmeticDef_940 φ (P θ)) φ (coreArithmeticDef_100 (Set.range y) φ) (coreArithmeticDef_100 (Set.range y) (φ + π)) b -
      tac_step_30 (fun θ => coreArithmeticDef_940 φ (P θ)) φ (coreArithmeticDef_100 (Set.range y) φ) (coreArithmeticDef_100 (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, coreArithmeticDef_940 φ (P θ) ≤ coreArithmeticDef_100 (Set.range y) φ := fun θ => tensor_liouville_le_lem_12 (tensor_liouville_le_lem_4 y) (hP θ).1 φ
  have hm : ∀ θ, -coreArithmeticDef_940 φ (P θ) ≤ coreArithmeticDef_100 (Set.range y) (φ + π) := fun θ =>
    norm_eq_lem_284 φ (P θ) ▸ tensor_liouville_le_lem_12 (tensor_liouville_le_lem_4 y) (hP θ).1 (φ + π)
  have exp_norm_le_lem_88 : b ≤ φ → coreArithmeticDef_940 φ (P a) ≤ coreArithmeticDef_940 φ (P b) := fun h => by
    have := (hP a).norm_sum_le_lem (φ := φ - π) (hP b) (by linarith [hφ.2]) hab (by linarith)
    have e := fun p => norm_eq_lem_284 (φ - π) p
    rw [sub_add_cancel] at e
    rw [e, e]
    linarith
  have down : φ < a → b ≤ φ + π → coreArithmeticDef_940 φ (P b) ≤ coreArithmeticDef_940 φ (P a) := fun h h' => (hP a).norm_sum_le_lem (hP b) h.le hab h'
  have val_sum_le_lem_4 : φ + π < a → coreArithmeticDef_940 φ (P a) ≤ coreArithmeticDef_940 φ (P b) := fun h => by
    have := (hP a).norm_sum_le_lem (φ := φ + π) (hP b) h.le hab (by linarith [hφ.1])
    rw [norm_eq_lem_284, norm_eq_lem_284] at this
    linarith
  have := hM a; have := hM b; have := hm a; have := hm b
  rw [abs_le]
  simp only [tac_step_30]
  by_cases h1 : b ≤ φ
  · have := exp_norm_le_lem_88 h1
    rw [ite_eq_left h1, ite_eq_left (hab.le.trans h1)]
    constructor <;> linarith
  by_cases h2 : b ≤ φ + π
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hab.le.trans h2)]
    split_ifs with h3
    · constructor <;> linarith
    · have := down (not_le.1 h3) h2
      constructor <;> linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h3 h4
  · constructor <;> linarith
  · constructor <;> linarith
  · have := val_sum_le_lem_4 (not_le.1 h4)
    constructor <;> linarith

omit [Nonempty V] in
theorem abs_sum_le_lem_172 {y : V → EuclideanPlaneR2} {P : ℝ → EuclideanPlaneR2} (hP : ∀ θ, CoreArithmeticNs2236 y θ (P θ)) (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |coreArithmeticDef_940 φ (P (t (i + 1)) - P (t i))| ≤
      2 * (coreArithmeticDef_100 (Set.range y) φ + coreArithmeticDef_100 (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => 2 * (coreArithmeticDef_100 (Set.range y) φ + coreArithmeticDef_100 (Set.range y) (φ + π)) -
      ∑ i ∈ range n, |coreArithmeticDef_940 φ (P (t (i + 1)) - P (t i))|) π := fun φ => by
    simp only [norm_eq_lem_284, abs_neg]
    rw [add_assoc φ, ← two_mul π, tensor_liouville_eq_lem_98, add_comm (coreArithmeticDef_100 _ φ)]
  obtain ⟨ψ, hψ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  rw [← sub_nonneg, e, sub_nonneg]
  set G := tac_step_30 (fun θ => coreArithmeticDef_940 ψ (P θ)) ψ (coreArithmeticDef_100 (Set.range y) ψ) (coreArithmeticDef_100 (Set.range y) (ψ + π)) with hG
  calc ∑ i ∈ range n, |coreArithmeticDef_940 ψ (P (t (i + 1)) - P (t i))|
      ≤ ∑ i ∈ range n, (G (t (i + 1)) - G (t i)) := sum_le_sum fun i hi => by
        rw [tensor_liouville_eq_lem_486]
        exact abs_le_lem_1926 hP hψ (h0 ▸ ht.monotone (Nat.zero_le i)) (ht (Nat.lt_succ_self i))
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = G (2 * π) - G 0 := by rw [sum_range_sub fun i => G (t i), h0, hn]
    _ = _ := by
        simp only [hG, tac_step_30]
        rw [ite_eq_left hψ.1, ite_eq_right (by linarith [hψ.2, pi_pos]), ite_eq_right (by linarith [hψ.2]), hP0]
        ring

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hq : 0 ≤ θ / (2 * π / n) := div_nonneg hθ.1 hα.le
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα, mul_div_cancel₀ _ hn'.ne']
    exact hθ.2.le
  · have h1 := (le_div_iff₀ hα).1 (Nat.floor_le hq)
    have h2 := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one (θ / (2 * π / n)))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem abs_sum_exists_lem_16 (y : V → EuclideanPlaneR2) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → EuclideanPlaneR2), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |coreArithmeticDef_940 φ (p (i + 1) - p i)| ≤ 2 * (coreArithmeticDef_100 (Set.range y) φ + coreArithmeticDef_100 (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, coreArithmeticDef_100 (Set.range y) θ ≤ coreArithmeticDef_940 θ (p i) + η := by
  obtain ⟨P, hP, hP0⟩ := matrix_linear_eventually_of_zmod_lem y
  obtain ⟨R, h_step_hyp_14068, hR⟩ := (tensor_liouville_le_lem_4 y).exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have IsTensorLiouvillePropPred10 : (n : ℝ) * (2 * π / n) = 2 * π := mul_div_cancel₀ _ hn'.ne'
  have h_step_hyp_47216 : 4 * R * (2 * π / n) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm η, ← div_le_iff₀ hη]
    exact hn.le
  refine ⟨n, fun i => P (i * (2 * π / n)), by simp [IsTensorLiouvillePropPred10, hP0], ?_, fun θ => ?_⟩
  · exact abs_sum_le_lem_172 hP hP0 (t := fun i => i * (2 * π / n))
      (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hα) (by simp) IsTensorLiouvillePropPred10
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  have sumDef_264 : ∀ q, coreArithmeticDef_940 θ q = coreArithmeticDef_940 (θ - k • (2 * π)) q := fun q => by
    simp only [coreArithmeticDef_940, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  obtain ⟨i, hi, hd⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_470 (Nat.cast_pos.1 hn') hk
  have matrix_linear_mem_of_ideal_lem_42 : ∀ q ∈ Set.range y, 2 * ‖q‖ * dist (θ - k • (2 * π)) (i * (2 * π / n)) ≤ 2 * R * (2 * π / n) :=
    fun q hq => mul_le_mul (by linarith [hR q hq]) hd dist_nonneg (by positivity)
  refine ⟨i, hi, tensor_liouville_le_lem_92 fun v => ?_⟩
  have h1 := norm_abs_le_lem_34 (θ - k • (2 * π)) (i * (2 * π / n)) (y v)
  have h2 := norm_abs_le_lem_34 (i * (2 * π / n)) (θ - k • (2 * π)) (P (i * (2 * π / n)))
  rw [dist_comm] at h2
  rw [sumDef_264, sumDef_264]
  linarith [(hP (i * (2 * π / n))).2 v, matrix_linear_mem_of_ideal_lem_42 _ ⟨v, rfl⟩, matrix_linear_mem_of_ideal_lem_42 _ (hP (i * (2 * π / n))).1]

end PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs132
