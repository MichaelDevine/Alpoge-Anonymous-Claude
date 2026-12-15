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
namespace AnalyticZeroFree.ConvexMeasureNs1640
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem artin_galois_prop_of_prime_lem_60 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.ConvexMeasureNs74 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.ConvexMeasureNs74 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, core_arithmetic_eq_zero_lem_46, hfe.trans he, hf⟩

private theorem artin_galois_le_lem_1946 {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

private theorem log_le_lem_510 {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L)
    (hlb : Real.log b ≤ 30 * L) (h_mem_hyp_2646 : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
  have h_le_hyp_4048 : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by linarith)
    exact_mod_cast this
  have polynomial_rings_eq_lem_496 : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 polynomial_rings_eq_lem_496) hcpos.ne', Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  push_cast
  linarith

private theorem artin_galois_eq_lem_6244 (η : ℝ) (l : ℝ) :
    (fun μ => (IsLogExistsPred6 η (μ / l)).toNNReal) = fun μ => IsConvexMeasureLePred6 η (μ / l) := by
  funext μ
  simp only [IsConvexMeasureLePred6, coreArithmeticDef_1768, IsLogExistsPred6]
  rw [max_comm]

theorem log_exp_le_of_galois_lem_2 (hP : IsLogExpSqrtExistsPred) : ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    ConvexMeasureNs2052 ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.ConvexMeasureNs78 (a ^ c) (Real.exp L) → ω.CoreArithmeticNs198 Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) (μ / l))
      (fun _ => q) (l * (∫ x, (IsConvexMeasureLePred140 L (IsConvexMeasureLePred6 η) x : ℝ)) * Real.log q + l * L ^ c₁) (L ^ c₁ / S) := by
  obtain ⟨mvpoly_poly_eq_lem_1628, h_step_hyp_22364⟩ := hP
  obtain ⟨convexMeasureDef_830, h_step_hyp_14344⟩ := measurable_log_le_lem (3 * mvpoly_poly_eq_lem_1628)
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hchain⟩ := measurable_log_prime_ne_zero_lem (convexMeasureDef_830 + 3)
  refine ⟨mvpoly_poly_eq_lem_1628 + convexMeasureDef_830 + mvpoly_poly_coeff_le_lem_92 + 60, ?_⟩
  intro c hc w ω S G L η l a Y b q _ _ hreg hL h_mem_hyp_2646 h_eq_hyp_7112 hLc hη val_fld_128 h_step_hyp_50598 h_step_hyp_18126 hla h_step_hyp_60828 haG hW hT h_le_hyp_8214 hlb h_eq_hyp_5914 hbq hlq
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have val_fld_5668 : (1 : ℝ) ≤ L := by linarith
  have h_step_hyp_54798 : mvpoly_poly_eq_lem_1628 ≤ c := by omega
  have h_card_hyp_30 : convexMeasureDef_830 ≤ c := by omega
  have h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ c := by omega
  have h_le_hyp_11872 : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 : L ^ 2 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ val_fld_5668 (by omega : 2 ≤ c)).trans hLc
  have val_fld_1586 : L ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have h_finrank_le_hyp_46 : (10000 : ℝ) ≤ L ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = L ^ 2 := by ring
  have val_fld_4420 : 10000 * L ≤ L ^ 3 := by
    have : L ^ 3 = L ^ 2 * L := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h_finrank_le_hyp_46 (by linarith)
  have h_le_hyp_6634 : 1000000 * L ≤ L ^ 4 := by
    calc 1000000 * L = (10000 * L) * 100 := by ring
      _ ≤ L ^ 3 * L := mul_le_mul val_fld_4420 hL (by norm_num) (by positivity)
      _ = L ^ 4 := by ring
  have h_le_hyp_15132 : 100 * (250 * L) ≤ √S := by linarith
  have h_finrank_le_hyp_28 : L ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact val_fld_1586.trans h2
  have h_le_hyp_13320 : 250 * L ≤ S := by linarith
  have h_le_hyp_8262 : L ^ convexMeasureDef_830 ≤ S := (pow_le_pow_right₀ val_fld_5668 h_card_hyp_30).trans (hLc.trans hq4)
  have h_le_hyp_3198 : L ^ mvpoly_poly_coeff_le_lem_92 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ val_fld_5668 h_eq_zero_hyp_128).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_le_hyp_14780 : (100 : ℝ) ≤ l := by linarith
  have val_fld_1682 : (1 : ℝ) ≤ l := by linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (2 : ℝ) ≤ l := by linarith
  have h_le_hyp_5094 : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 h_le_hyp_11872).trans h_step_hyp_18126
  have h_le_hyp_6500 : S ^ mvpoly_poly_eq_lem_1628 ≤ l := (pow_le_pow_right₀ hS1 h_step_hyp_54798).trans h_step_hyp_18126
  have h_eq_hyp_7112 : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk => (artin_galois_le_lem_1946 val_fld_1682 hla hk).trans haG
  have h_eq_hyp_1020 : l ^ mvpoly_poly_eq_lem_1628 ≤ (Y : ℝ) := (artin_galois_le_lem_1946 val_fld_1682 hla h_step_hyp_54798).trans h_step_hyp_60828
  have h_step_hyp_20602 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ mvpoly_poly_eq_lem_1628 ≤ (P : ℝ) ∧ Real.log P ≤ L ∧
      (P : ℝ) ≤ Real.exp L := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have h_le_hyp_1778 : l ^ 2 ≤ (P : ℝ) := (artin_galois_le_lem_1946 val_fld_1682 hla (by omega : 2 ≤ c)).trans h1
    have h_lt_hyp_200 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have h_ne_zero_hyp_236 : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right polynomial_rings_mem_of_mvpoly_poly_lem_170 (by linarith)
    refine ⟨h_le_hyp_1778, by linarith [h_ne_zero_hyp_236, show l ^ 2 = l * l by ring], (artin_galois_le_lem_1946 val_fld_1682 hla h_step_hyp_54798).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp L) := Real.log_le_log h_lt_hyp_200 h2
      _ = L := Real.log_exp L
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne b)
  have h_step_hyp_34224 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have h_le_hyp_1388 : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_mem_hyp_4380 : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := by
    intro P hP
    have h_lt_hyp_200 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    have := h_le_hyp_8214 P hP
    have : (P : ℝ) * S ^ 20 ≤ (P : ℝ) * S ^ 21 := mul_le_mul_of_nonneg_left h_le_hyp_1388 h_lt_hyp_200
    have : (0 : ℝ) ≤ (P : ℝ) * S ^ 21 := by positivity
    linarith
  have hceil : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hq₁ : b ^ 6 * ⌈S ^ 20⌉₊ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (NeZero.ne b)) (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  have : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨hq₁⟩
  have : NeZero (b ^ 6) := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  have h_log_hyp_500 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := log_le_lem_510 (NeZero.ne b) hS1 val_fld_5668 hlb h_mem_hyp_2646
  have h_step_hyp_45774 : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨h_log_hyp_500.trans h_le_hyp_13320, fun P hP => ?_⟩
    push_cast
    have := h_mem_hyp_4380 P hP
    have h_le_hyp_5532 : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have h_step_hyp_5678 : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      linarith
    · push_cast
      rw [pow_one]
      linarith [h_mem_hyp_4380 P hP]
  have h_le_hyp_11280 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    intro P hP
    push_cast
    have h_step_hyp_8564 : (7 : ℝ) ≤ (P : ℝ) := by exact_mod_cast ω.prop_fld_2172 P hP
    have h1 := h_le_hyp_8214 P hP
    have h_le_hyp_14404 : (0 : ℝ) ≤ S ^ 21 := by positivity
    have h2 : 8 * S ^ 21 ≤ (b : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (P : ℝ)) (by positivity : (0 : ℝ) ≤ 8 * S ^ 21)
      linarith
    have h3 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) ≤ (b : ℝ) * b :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (b : ℝ) * b ≤ (b : ℝ) ^ 6 := by
      have : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
      linarith
    have h5 : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) := by
      have e1 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) = 64 * (P : ℝ) * S ^ 40 * S ^ 2 := by ring
      rw [e1]
      have core_arithmetic_eq_lem_23628 : (10000 : ℝ) ≤ S ^ 2 := by
        calc (10000 : ℝ) = 100 * 100 := by norm_num
          _ ≤ S * S := mul_le_mul hS hS (by norm_num) (by linarith)
          _ = S ^ 2 := by ring
      have h_step_hyp_36616 : (0 : ℝ) ≤ (P : ℝ) * S ^ 40 := by positivity
      have := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 h_step_hyp_36616
      linarith
    linarith
  have hW' : ω.ConvexMeasureNs78 (l ^ mvpoly_poly_eq_lem_1628) (Real.exp (250 * L)) := fun P hP =>
    ⟨(h_step_hyp_20602 P hP).2.2.1, (h_step_hyp_20602 P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : ω.CoreArithmeticNs198 Y (S ^ mvpoly_poly_eq_lem_1628)⁻¹ := by
    intro P hP
    obtain ⟨h1, h2⟩ := hT P hP
    refine ⟨h1, h2.trans ?_⟩
    have hinv : (S ^ c)⁻¹ ≤ (S ^ mvpoly_poly_eq_lem_1628)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 h_step_hyp_54798)
    have hY : (0 : ℝ) ≤ Y := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hY
  obtain ⟨U, h_step_hyp_16730, val_fld_4958, hUI, h_step_hyp_10448⟩ := h_step_hyp_22364 w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW' hT' h_le_hyp_15132 h_le_hyp_6500
    (h_eq_hyp_7112 2 (by norm_num)) (h_eq_hyp_7112 3 (by norm_num)) (h_eq_hyp_7112 4 le_rfl) h_eq_hyp_1020 h_step_hyp_45774 h_log_hyp_500
  have h_log_le_hyp_12 : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => (h_step_hyp_20602 P hP).2.2.2.1
  have h_le_hyp_15112 : 250 * L ≤ L ^ 3 := by linarith
  have h_step_hyp_59160 : w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U) (fun _ => b ^ 6 * ⌈S ^ 20⌉₊)
      (l * L ^ (3 * mvpoly_poly_eq_lem_1628)) (200 / S) := by
    refine artin_galois_prop_of_prime_lem_60 h_step_hyp_10448 ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) h_le_hyp_15112 mvpoly_poly_eq_lem_1628
  have h_le_hyp_3278 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP => ⟨ω.prop_fld_2172 P hP, (h_step_hyp_20602 P hP).2.1⟩
  have ht := h_step_hyp_14344 w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) h_mem_hyp_2646 h_log_le_hyp_12 h_le_hyp_8262
    (by linarith) h_le_hyp_5094 (h_eq_hyp_7112 2 (by norm_num)) (h_eq_hyp_7112 4 le_rfl) (h_log_hyp_500.trans h_le_hyp_13320) hη val_fld_128 h_step_hyp_50598 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_le_hyp_3278 h_step_hyp_5678 h_le_hyp_11280 rfl
    h_step_hyp_16730 val_fld_4958 hUI h_step_hyp_59160
  rw [artin_galois_eq_lem_6244] at ht
  have h_lt_hyp_260 : 0 < η := hη
  have ht' : w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => IsConvexMeasureLePred6 η (μ / l))
      (fun _ => b ^ 6) (l * L ^ (convexMeasureDef_830 + 3)) (L ^ (convexMeasureDef_830 + 3) / S) := by
    refine artin_galois_prop_of_prime_lem_60 ht ?_ ?_
    · have h_step_hyp_45838 : 0 ≤ l * L ^ convexMeasureDef_830 := by positivity
      calc l * L ^ convexMeasureDef_830 / η = (l * L ^ convexMeasureDef_830) * (1 / η) := by ring
        _ ≤ (l * L ^ convexMeasureDef_830) * L := mul_le_mul_of_nonneg_left      h_step_hyp_50598 h_step_hyp_45838
        _ ≤ (l * L ^ convexMeasureDef_830) * L ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ val_fld_5668 (by norm_num)) h_step_hyp_45838
        _ = l * L ^ (convexMeasureDef_830 + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ L ^ (convexMeasureDef_830 + 3) := by
        have h2 : L ^ 3 ≤ L ^ (convexMeasureDef_830 + 3) := pow_le_pow_right₀ val_fld_5668 (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * L := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ L ^ (convexMeasureDef_830 + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω S G L l b (IsConvexMeasureLePred6 η) hreg hL h_mem_hyp_2646 h_log_le_hyp_12 h_le_hyp_3198 h_le_hyp_5094 (h_eq_hyp_7112 2 (by norm_num))
    (fun P hP => (h_step_hyp_20602 P hP).1) (cont_measurable_eq_lem_2 η) (convex_measure_le_lem_3294 hη)
    (fun x hx => convex_measure_le_lem_2608 hη val_fld_128 x hx) (fun x hx => convex_measure_mem_lem_176 hη val_fld_128 polynomial_rings_mem_of_mvpoly_poly_lem_170 x hx) h_le_hyp_8214 hlb ht' q h_eq_hyp_5914
    hbq hlq
  refine artin_galois_prop_of_prime_lem_60 hc ?_ ?_
  · have : l * L ^ mvpoly_poly_coeff_le_lem_92 ≤ l * L ^ (mvpoly_poly_eq_lem_1628 + convexMeasureDef_830 + mvpoly_poly_coeff_le_lem_92 + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5668 (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ val_fld_5668 (by omega)) (by linarith)
