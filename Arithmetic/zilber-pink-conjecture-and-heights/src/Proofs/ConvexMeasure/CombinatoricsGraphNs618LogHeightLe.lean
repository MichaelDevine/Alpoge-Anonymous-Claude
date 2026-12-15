module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPolyNe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExistsPred6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart50

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.log_height_le_lem {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.ConvexMeasureNs74 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.ConvexMeasureNs74 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, core_arithmetic_eq_zero_lem_46, hfe.trans he, hf⟩

theorem matrix_linear_le_of_submodule_lem_4 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) : x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

theorem convex_measure_le_lem_4358 {S : ℝ} (hS : 0 ≤ S) : (S ^ (1 / 4 : ℝ)) ^ 4 = S := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

theorem convex_measure_le_lem_3088 {L S : ℝ} {c : ℕ} (hc : 1 ≤ c) (hL : 100 ≤ L) (hS : 0 ≤ S)
    (h : L ^ c ≤ S ^ (1 / 4 : ℝ)) : L ^ 4 ≤ S := by
  have h1 : L ≤ L ^ c := le_self_pow₀ (by linarith) (by omega)
  have h2 : L ≤ S ^ (1 / 4 : ℝ) := h1.trans h
  have h3 := pow_le_pow_left₀ (by linarith) h2 4
  rwa [convex_measure_le_lem_4358 hS] at h3

theorem log_le_lem_280 {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L) (hlb : Real.log b ≤ 30 * L)
    (h_mem_hyp_2646 : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
  have h_le_hyp_4048 : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hc0 : (⌈S ^ 20⌉₊ : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ ⌈S ^ 20⌉₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
    linarith
  have polynomial_rings_eq_lem_496 : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hc0)
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 polynomial_rings_eq_lem_496) hc0, Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have core_arithmetic_eq_lem_23628 : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [core_arithmetic_eq_lem_23628]
  linarith

theorem convex_measure_le_lem_1780 {l L η : ℝ} (hl : 0 ≤ l) (hL : 1 ≤ L) (hη : 0 < η) (h_step_hyp_50598 : 1 / η ≤ L) (c : ℕ) :
    l * L ^ c / η ≤ l * L ^ (c + 3) := by
  have h3 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  have h2 : 1 / η ≤ L ^ 3 := h_step_hyp_50598.trans h3
  have hA : 0 ≤ l * L ^ c := mul_nonneg hl (by positivity)
  calc l * L ^ c / η = l * L ^ c * (1 / η) := by ring
    _ ≤ l * L ^ c * L ^ 3 := mul_le_mul_of_nonneg_left h2 hA
    _ = l * L ^ (c + 3) := by ring

theorem convex_measure_le_lem_4366 {S L η : ℝ} (hS : 0 < S) (hL : 100 ≤ L) (hη : 0 < η) (h_step_hyp_50598 : 1 / η ≤ L) (c : ℕ) :
    900 / (η * S) ≤ L ^ (c + 3) / S := by
  have val_fld_5668 : 1 ≤ L := by linarith
  have val_fld_128 : 1 ≤ L * η := by
    have := (div_le_iff₀ hη).1 h_step_hyp_50598
    linarith
  have h_finrank_le_hyp_46 : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
  have h_step_hyp_15096 : 900 ≤ L * L * (L * η) := by
    have : L * L * 1 ≤ L * L * (L * η) := mul_le_mul_of_nonneg_left val_fld_128 (by positivity)
    linarith
  have hc : 1 ≤ L ^ c := one_le_pow₀ val_fld_5668
  have h_eq_hyp_322 : 900 ≤ L ^ (c + 3) * η := by
    have : L * L * (L * η) = L ^ 3 * η := by ring
    have h3 : L ^ 3 * η ≤ L ^ c * L ^ 3 * η := by
      have : 0 ≤ L ^ 3 * η := by positivity
      nlinarith
    rw [pow_add]
    linarith
  rw [div_le_div_iff₀ (by positivity) hS]
  have := mul_le_mul_of_nonneg_right h_eq_hyp_322 hS.le
  linarith

set_option maxHeartbeats 800000 in
theorem log_exp_le_of_galois_lem_2 (hP : IsLogExpSqrtExistsPred) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L η l a : ℝ) (Y b q : ℕ)
    [NeZero b] [NeZero q],
    ConvexMeasureNs2052 ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.ConvexMeasureNs78 (a ^ c) (Real.exp L) → ω.CoreArithmeticNs198 Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) (μ / l))
      (fun _ => q) (l * (∫ x, (IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) x : ℝ)) * Real.log q + l * L ^ c) (L ^ c / S) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := measurable_log_le_lem (3 * c₁)
  obtain ⟨c₃, hc₃⟩ := measurable_log_prime_ne_zero_lem (c₂ + 3)
  refine ⟨c₁ + c₂ + c₃ + 60, ?_⟩
  intro w ω S G L η l a Y b q _ _ hreg hL h_finrank_le_hyp_28 h_eq_hyp_4060 hLc h_lt_hyp_1032 hη h_step_hyp_50598 h_step_hyp_18126 hla h_step_hyp_60828 haG hW hT hb hlb hq hbq hlq
  set c := c₁ + c₂ + c₃ + 60 with h_step_hyp_53444
  have h_le_hyp_1344 : 100 ≤ S := hreg.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have val_fld_5668 : 1 ≤ L := by linarith
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_le_hyp_14780 : 100 ≤ l := by linarith
  have val_fld_1682 : 1 ≤ l := by linarith
  have polynomial_rings_lt_lem_106 : 1 ≤ a := val_fld_1682.trans hla
  have val_fld_1586 : L ^ 4 ≤ S := convex_measure_le_lem_3088 (by omega) hL hS0 hLc
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have norm_le_lem_540 : S ^ (1 / 4 : ℝ) ≤ √S := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_step_hyp_54010 : ∀ m : ℕ, m ≤ c → L ^ m ≤ L ^ c := fun m hm => pow_le_pow_right₀ val_fld_5668 hm
  have h_le_hyp_13320 : 250 * L ≤ S := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
  have hPa : ∀ P ∈ ω.S, a ^ c ≤ (P : ℝ) := fun P hP => (hW P hP).1
  have h_log_hyp_206 : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => by
    have hpos : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) (hPa P hP)
    exact (Real.log_le_iff_le_exp hpos).2 (hW P hP).2
  have matrix_linear_eq_lem_2406 : a ^ 2 ≤ a ^ c := pow_le_pow_right₀ polynomial_rings_lt_lem_106 (by omega)
  have h_sqrt_hyp_38 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) := fun P hP =>
    (pow_le_pow_left₀ (by linarith) hla 2).trans (matrix_linear_eq_lem_2406.trans (hPa P hP))
  have h_le_hyp_12226 : ∀ P ∈ ω.S, 2 * l ≤ (P : ℝ) := fun P hP => by nlinarith [h_sqrt_hyp_38 P hP]
  have h_step_hyp_8564 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P := fun P hP => by
    refine ⟨?_, h_le_hyp_12226 P hP⟩
    have : (7 : ℝ) ≤ P := by linarith [h_le_hyp_12226 P hP]
    exact_mod_cast this
  have val_fld_4718 : l ^ 2 ≤ G := (matrix_linear_le_of_submodule_lem_4 val_fld_1682 hla (by norm_num)).trans haG
  have val_fld_4290 : l ^ 3 ≤ G := (matrix_linear_le_of_submodule_lem_4 val_fld_1682 hla (by norm_num)).trans haG
  have val_fld_2790 : l ^ 4 ≤ G := (pow_le_pow_left₀ (by linarith) hla 4).trans haG
  have h_le_hyp_5094 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 (by omega)).trans h_step_hyp_18126
  have polynomial_rings_eq_lem_496 : b ≠ 0 := NeZero.ne b
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr polynomial_rings_eq_lem_496
  have h_ne_zero_hyp_62 : ⌈S ^ 20⌉₊ ≠ 0 := by
    intro h0; rw [Nat.ceil_eq_zero] at h0; have : (0 : ℝ) < S ^ 20 := by positivity
    linarith
  haveI : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨Nat.mul_ne_zero (pow_ne_zero 6 polynomial_rings_eq_lem_496) h_ne_zero_hyp_62⟩
  haveI : NeZero (b ^ 6) := ⟨pow_ne_zero 6 polynomial_rings_eq_lem_496⟩
  have h_log_le_hyp_402 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := log_le_lem_280 polynomial_rings_eq_lem_496 hS1 val_fld_5668 hlb h_finrank_le_hyp_28
  have h_step_hyp_34224 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
  have hPb : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := fun P hP => by
    have h := hb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
    nlinarith
  have h_step_hyp_45774 : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := fun _ => by
    refine ⟨h_log_le_hyp_402.trans h_le_hyp_13320, fun P hP => ?_⟩
    have hc : S ^ 20 ≤ (⌈S ^ 20⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    have h1 := hPb P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one]
    calc 4 * (P : ℝ) * S ^ 20 ≤ b := h1
      _ ≤ (b : ℝ) ^ 6 := h_step_hyp_34224
      _ = (b : ℝ) ^ 6 * 1 := (mul_one _).symm
      _ ≤ (b : ℝ) ^ 6 * ⌈S ^ 20⌉₊ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (one_le_pow₀ hS1).trans hc
  have hT₁ : ω.CoreArithmeticNs198 Y (S ^ c₁)⁻¹ := fun P hP => by
    refine ⟨(hT P hP).1, (hT P hP).2.trans ?_⟩
    have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    have : (S ^ c)⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
    nlinarith
  have hW₁ : ω.ConvexMeasureNs78 (l ^ c₁) (Real.exp (250 * L)) := fun P hP => by
    refine ⟨(matrix_linear_le_of_submodule_lem_4 val_fld_1682 hla (by omega)).trans (hW P hP).1, (hW P hP).2.trans ?_⟩
    exact Real.exp_le_exp.2 (by linarith)
  have hsq : 100 * (250 * L) ≤ √S := by
    have h4 : L ^ 4 ≤ L ^ c := h_step_hyp_54010 4 (by omega)
    have h3 : 25000 * L ≤ L ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 100) hL 3]
    linarith [hLc.trans norm_le_lem_540]
  obtain ⟨U, h_step_hyp_16730, val_fld_4958, h_eq_hyp_8038, h_le_hyp_5316⟩ := hc₁ w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW₁ hT₁ hsq ((pow_le_pow_right₀ hS1 (by omega)).trans h_step_hyp_18126) val_fld_4718 val_fld_4290 val_fld_2790
    ((matrix_linear_le_of_submodule_lem_4 val_fld_1682 hla (by omega)).trans h_step_hyp_60828) h_step_hyp_45774 h_log_le_hyp_402
  have h_le_hyp_162 : (250 * L) ^ c₁ ≤ L ^ (3 * c₁) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by linarith)
    have h_finrank_le_hyp_46 : (100 : ℝ) * 100 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
    calc 250 * L ≤ (L * L) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = L ^ 3 := by ring
  have h_eq_hyp_3188 := h_le_hyp_5316.log_height_le_lem (mul_le_mul_of_nonneg_left h_le_hyp_162 (by linarith)) le_rfl
  have h_step_hyp_5678 : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => b ^ 6) := fun _ => by
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      linarith
    · push_cast; rw [pow_one]; exact (hPb P hP).trans h_step_hyp_34224
  have h_le_hyp_11280 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ (b ^ 6 : ℕ) := fun P hP => by
    have h := hb P hP
    have hP1 : (1 : ℝ) ≤ P := by linarith [h_le_hyp_12226 P hP]
    have h_ne_zero_hyp_1932 : (8 * (P : ℝ) * S ^ 21) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have h_step_hyp_41790 : S ^ 40 * S ^ 2 = S ^ 42 := by ring
    have : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) ^ 2 := by
      have val_fld_6544 : (100 : ℝ) ≤ S ^ 2 := (by norm_num : (100 : ℝ) ≤ 100 ^ 2).trans (pow_le_pow_left₀ (by norm_num) h_le_hyp_1344 2)
      have h_step_hyp_36616 : 0 ≤ (P : ℝ) * S ^ 40 := by positivity
      have h_le_hyp_974 : (100 : ℝ) ≤ 64 * (P : ℝ) * S ^ 2 := by
        have : S ^ 2 ≤ (P : ℝ) * S ^ 2 := le_mul_of_one_le_left (by positivity) hP1
        linarith
      have key : (8 * (P : ℝ) * S ^ 21) ^ 2 - 100 * (P : ℝ) * S ^ 40 =
          ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := by ring
      have : 0 ≤ ((P : ℝ) * S ^ 40) * (64 * (P : ℝ) * S ^ 2 - 100) := mul_nonneg h_step_hyp_36616 (by linarith)
      linarith
    push_cast
    linarith
  have h_le_hyp_2070 : 100 * L ≤ √S := by
    have h1 : 100 * L ≤ L ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by linarith)
    linarith [h_step_hyp_54010 2 (by omega), hLc, norm_le_lem_540]
  have h_eq_hyp_814 := hc₂ w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) h_finrank_le_hyp_28 h_log_hyp_206
    ((h_step_hyp_54010 c₂ (by omega)).trans (hLc.trans hq4)) h_le_hyp_2070
    h_le_hyp_5094 val_fld_4718 val_fld_2790 (h_log_le_hyp_402.trans h_le_hyp_13320) h_lt_hyp_1032 hη h_step_hyp_50598 (by linarith) h_step_hyp_8564 h_step_hyp_5678 h_le_hyp_11280 (by push_cast; ring) h_step_hyp_16730 val_fld_4958 h_eq_hyp_8038 h_eq_hyp_3188
  have h_eq_hyp_9734 : (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => (IsLogExistsPred6 η (μ / l)).toNNReal) =
      (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => IsConvexMeasureLePred6 η (μ / l)) := by
    funext P u
    congr 1
    funext μ
    simp only [IsConvexMeasureLePred6, coreArithmeticDef_1768, IsLogExistsPred6]
    rw [max_comm]
  rw [h_eq_hyp_9734] at h_eq_hyp_814
  have h_eq_hyp_8382 := h_eq_hyp_814.log_height_le_lem (convex_measure_le_lem_1780 (le_trans zero_le_one val_fld_1682) val_fld_5668 h_lt_hyp_1032 h_step_hyp_50598 c₂)
    (convex_measure_le_lem_4366 (lt_of_lt_of_le one_pos hS1) hL h_lt_hyp_1032 h_step_hyp_50598 c₂)
  have h_step_hyp_44430 := hc₃ w ω S G L l b (IsConvexMeasureLePred6 η) hreg hL h_finrank_le_hyp_28 h_log_hyp_206 (h_step_hyp_54010 c₃ (by omega) |>.trans hLc) h_le_hyp_5094 val_fld_4718
    h_sqrt_hyp_38 (cont_measurable_eq_lem_2 η) (convex_measure_le_lem_3294 h_lt_hyp_1032) (fun x hx => convex_measure_le_lem_2608 h_lt_hyp_1032 hη x hx)
    (convex_measure_mem_lem_176 h_lt_hyp_1032 hη (by linarith)) hb hlb h_eq_hyp_8382 q hq hbq hlq
  refine h_step_hyp_44430.log_height_le_lem ?_ ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_step_hyp_54010 c₃ (by omega)) (le_trans zero_le_one val_fld_1682))
  · exact div_le_div_of_nonneg_right (h_step_hyp_54010 c₃ (by omega)) hS0
