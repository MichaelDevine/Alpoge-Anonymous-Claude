module

public import Proofs.ConvexMeasure.CoreArithmeticNs3408MatrixLinearEq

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

theorem abs_sum_le_lem_90 (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n)
    (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]; exact this hj hi (by omega)
  have h1 := abs_sum_le_lem_48 g (Nat.zero_le i)
  have h2 := abs_sum_le_lem_48 g hij
  have h3 := abs_sum_le_lem_48 g hj
  rw [range_zero, sum_empty, sub_zero] at h1
  rw [hn] at h3
  linarith [abs_sub_le (g i) (g 0) (g j), abs_sub_comm (g i) (g j)]

def CoreArithmeticNs2236 (y : V → EuclideanPlaneR2) (θ : ℝ) (p : EuclideanPlaneR2) : Prop := p ∈ Set.range y ∧ ∀ v, coreArithmeticDef_940 θ (y v) ≤ coreArithmeticDef_940 θ p

omit [Fintype V] [Nonempty V] in
theorem CoreArithmeticNs2236.le {y : V → EuclideanPlaneR2} {θ θ' : ℝ} {p q : EuclideanPlaneR2} (hp : CoreArithmeticNs2236 y θ p) (hq : CoreArithmeticNs2236 y θ' q) :
    coreArithmeticDef_940 θ q ≤ coreArithmeticDef_940 θ p := by
  obtain ⟨v, rfl⟩ := hq.1
  exact hp.2 v

theorem CoreArithmeticNs2236.convex_measure_eq_lem_82 {y : V → EuclideanPlaneR2} {θ : ℝ} {p : EuclideanPlaneR2} (hp : CoreArithmeticNs2236 y θ p) :
    coreArithmeticDef_100 (Set.range y) θ = coreArithmeticDef_940 θ p := by
  obtain ⟨v, rfl⟩ := hp.1
  exact le_antisymm (tensor_liouville_le_lem_92 hp.2) (tensor_liouville_le_lem_242 y v θ)

theorem matrix_linear_eventually_of_zmod_lem (y : V → EuclideanPlaneR2) : ∃ P : ℝ → EuclideanPlaneR2, (∀ θ, CoreArithmeticNs2236 y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose v core_arithmetic_eq_lem_15176 using fun f : EuclideanPlaneR2 → ℝ => Finite.exists_max (f ∘ y)
  have h : coreArithmeticDef_940 (2 * π) = coreArithmeticDef_940 0 := by funext p; simp [coreArithmeticDef_940]
  exact ⟨fun θ => y (v (coreArithmeticDef_940 θ)), fun θ => ⟨⟨_, rfl⟩, core_arithmetic_eq_lem_15176 (coreArithmeticDef_940 θ)⟩, congrArg (y ∘ v) h⟩

omit [Fintype V] [Nonempty V] in
theorem CoreArithmeticNs2236.norm_sum_le_lem {y : V → EuclideanPlaneR2} {φ a b : ℝ} {p q : EuclideanPlaneR2} (hp : CoreArithmeticNs2236 y a p) (hq : CoreArithmeticNs2236 y b q) (ha : φ ≤ a)
    (hab : a < b)
    (hb : b ≤ φ + π) : coreArithmeticDef_940 φ q ≤ coreArithmeticDef_940 φ p := by
  rcases ha.eq_or_lt with rfl | ha
  · exact hp.le hq
  have h1 := hp.le hq
  have h2 := hq.le hp
  have s1 := sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith)
  have s2 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have witt_subspace_eq_lem_2272 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : sin (b - a) * (coreArithmeticDef_940 φ q - coreArithmeticDef_940 φ p) =
      sin (b - φ) * (coreArithmeticDef_940 a q - coreArithmeticDef_940 a p) - sin (a - φ) * (coreArithmeticDef_940 b q - coreArithmeticDef_940 b p) := by
    simp only [coreArithmeticDef_940, sin_sub]; ring
  nlinarith [mul_nonneg s2 (sub_nonneg.2 h1), mul_nonneg witt_subspace_eq_lem_2272 (sub_nonneg.2 h2)]

private def tac_step_30 (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem abs_le_lem_1926 {y : V → EuclideanPlaneR2} {P : ℝ → EuclideanPlaneR2} (hP : ∀ θ, CoreArithmeticNs2236 y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |coreArithmeticDef_940 φ (P b) - coreArithmeticDef_940 φ (P a)| ≤
      tac_step_30 (fun θ => coreArithmeticDef_940 φ (P θ)) φ (coreArithmeticDef_100 (Set.range y) φ) (coreArithmeticDef_100 (Set.range y) (φ + π)) b -
      tac_step_30 (fun θ => coreArithmeticDef_940 φ (P θ)) φ (coreArithmeticDef_100 (Set.range y) φ) (coreArithmeticDef_100 (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, coreArithmeticDef_940 φ (P θ) ≤ coreArithmeticDef_100 (Set.range y) φ ∧
      -coreArithmeticDef_940 φ (P θ) ≤ coreArithmeticDef_100 (Set.range y) (φ + π) := fun θ => by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (hP θ).1
    rw [← core_arithmetic_eq_lem_15176, ← norm_eq_lem_284]; exact ⟨tensor_liouville_le_lem_242 y v φ, tensor_liouville_le_lem_242 y v _⟩
  have hsub : ∀ p, coreArithmeticDef_940 (φ - π) p = -coreArithmeticDef_940 φ p := fun p => by
    have := norm_eq_lem_284 (φ - π) p; rw [sub_add_cancel] at this; linarith
  have exp_norm_le_lem_88 : b ≤ φ → coreArithmeticDef_940 φ (P a) ≤ coreArithmeticDef_940 φ (P b) := fun h => by
    have := CoreArithmeticNs2236.norm_sum_le_lem (φ := φ - π) (hP a) (hP b) (by linarith [hφ.2]) hab (by linarith)
    rw [hsub, hsub] at this; linarith
  have down : φ < a → b ≤ φ + π → coreArithmeticDef_940 φ (P b) ≤ coreArithmeticDef_940 φ (P a) := fun h h' =>
    CoreArithmeticNs2236.norm_sum_le_lem (hP a) (hP b) h.le hab h'
  have val_sum_le_lem_4 : φ + π < a → coreArithmeticDef_940 φ (P a) ≤ coreArithmeticDef_940 φ (P b) := fun h => by
    have := CoreArithmeticNs2236.norm_sum_le_lem (φ := φ + π) (hP a) (hP b) h.le hab (by linarith [hφ.1])
    rw [norm_eq_lem_284, norm_eq_lem_284] at this; linarith
  obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := hM a
  obtain ⟨hb1, hb2⟩ := hM b
  simp only [tac_step_30]
  rw [abs_le]
  rcases le_or_gt b φ with h1 | h1
  · rw [if_pos h1, if_pos (hab.le.trans h1)]; constructor <;> linarith [exp_norm_le_lem_88 h1]
  rcases le_or_gt a φ with h2 | h2
  · rw [if_neg (not_le.2 h1), if_pos h2]; split_ifs <;> constructor <;> linarith
  rw [if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
  rcases le_or_gt b (φ + π) with h3 | h3
  · rw [if_pos h3, if_pos (hab.le.trans h3)]; constructor <;> linarith [down h2 h3]
  rw [if_neg (not_le.2 h3)]
  rcases le_or_gt a (φ + π) with h4 | h4
  · rw [if_pos h4]; constructor <;> linarith
  · rw [if_neg (not_le.2 h4)]; constructor <;> linarith [val_sum_le_lem_4 h4]

omit [Nonempty V] in
theorem abs_sum_le_lem_172 {y : V → EuclideanPlaneR2} {P : ℝ → EuclideanPlaneR2} (hP : ∀ θ, CoreArithmeticNs2236 y θ (P θ))
    (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |coreArithmeticDef_940 φ (P (t (i + 1)) - P (t i))| ≤
      2 * (coreArithmeticDef_100 (Set.range y) φ + coreArithmeticDef_100 (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => ∑ i ∈ range n, |coreArithmeticDef_940 φ (P (t (i + 1)) - P (t i))| -
      2 * (coreArithmeticDef_100 (Set.range y) φ + coreArithmeticDef_100 (Set.range y) (φ + π))) π := fun φ => by
    simp only [norm_eq_lem_284, abs_neg, add_assoc, ← two_mul, tensor_liouville_eq_lem_98 (Set.range y) φ]; ring
  rw [← sub_nonpos]
  obtain ⟨φ, hφ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  refine e.trans_le (sub_nonpos.2 ?_)
  set C := tac_step_30 (fun θ => coreArithmeticDef_940 φ (P θ)) φ (coreArithmeticDef_100 (Set.range y) φ) (coreArithmeticDef_100 (Set.range y) (φ + π))
    with hC
  calc _ ≤ ∑ i ∈ range n, (C (t (i + 1)) - C (t i)) := sum_le_sum fun i hi => by
        rw [tensor_liouville_eq_lem_486]
        exact abs_le_lem_1926 hP hφ (h0 ▸ ht.monotone i.zero_le) (ht i.lt_succ_self)
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = C (t n) - C (t 0) := sum_range_sub (fun i => C (t i)) n
    _ = _ := by
        rw [hn, h0, hC]
        simp only [tac_step_30]
        rw [if_neg (show ¬ 2 * π ≤ φ by linarith [hφ.2, pi_pos]),
          if_neg (show ¬ 2 * π ≤ φ + π by linarith [hφ.2]), if_pos hφ.1, hP0]
        ring

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hα : 0 < 2 * π / n := div_pos two_pi_pos (Nat.cast_pos.2 hn)
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα]
    have : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
    linarith [hθ.2]
  have h1 := Nat.floor_le (div_nonneg hθ.1 hα.le)
  have h2 := Nat.lt_floor_add_one (θ / (2 * π / n))
  rw [le_div_iff₀ hα] at h1
  rw [div_lt_iff₀ hα] at h2
  rw [Real.dist_eq, abs_le]; constructor <;> nlinarith

theorem abs_sum_exists_lem_16 (y : V → EuclideanPlaneR2) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → EuclideanPlaneR2), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |coreArithmeticDef_940 φ (p (i + 1) - p i)| ≤
      2 * (coreArithmeticDef_100 (Set.range y) φ + coreArithmeticDef_100 (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, coreArithmeticDef_100 (Set.range y) θ ≤ coreArithmeticDef_940 θ (p i) + η := by
  obtain ⟨R, hR, hy⟩ := (tensor_liouville_le_lem_4 y).exists_pos_norm_le
  obtain ⟨P, hP, hP0⟩ := matrix_linear_eventually_of_zmod_lem y
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := (div_pos (by positivity) hη).trans hn
  set α := 2 * π / n with h_step_hyp_14762
  have hα : 0 < α := div_pos two_pi_pos core_arithmetic_le_lem_1142
  have hnα : (n : ℝ) * α = 2 * π := by rw [h_step_hyp_14762]; field_simp
  have hR' : 4 * R * α < η := by
    rw [div_lt_iff₀ hη] at hn
    have := congrArg (4 * R * ·) hnα
    nlinarith
  refine ⟨n, fun i => P (i * α), by simp [hnα, hP0], fun φ => ?_, fun θ => ?_⟩
  · exact abs_sum_le_lem_172 hP hP0 (t := fun i => i * α)
      (fun a b h => mul_lt_mul_of_pos_right (Nat.cast_lt.2 h) hα) (by simp) hnα φ
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  obtain ⟨i, hi, hd⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_470 (Nat.cast_pos.1 core_arithmetic_le_lem_1142) hk
  rw [← h_step_hyp_14762] at hd
  have e : ∀ q, coreArithmeticDef_940 θ q = coreArithmeticDef_940 (θ - k • (2 * π)) q := fun q => by
    simp [coreArithmeticDef_940, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  refine ⟨i, hi, tensor_liouville_le_lem_92 fun v => ?_⟩
  simp only [e]
  have h1 := norm_abs_le_lem_34 (θ - k • (2 * π)) (i * α) (y v)
  have h2 := norm_abs_le_lem_34 (i * α) (θ - k • (2 * π)) (P (i * α))
  rw [dist_comm] at h2
  have h3 := (hP (i * α)).2 v
  have core_arithmetic_exists_lem_828 := dist_nonneg (x := θ - k • (2 * π)) (y := (i : ℝ) * α)
  linarith [mul_le_mul (hy _ ⟨v, rfl⟩) hd core_arithmetic_exists_lem_828 hR.le, mul_le_mul (hy _ (hP (i * α)).1) hd core_arithmetic_exists_lem_828 hR.le]

end PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs132
