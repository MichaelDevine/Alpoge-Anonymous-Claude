module

public import Proofs.ArtinGalois.ArtinGaloisNs38CombinatoricsGraph260
public import Proofs.ArtinGalois.QuantitativeCardLt12
public import Proofs.CombinatoricsGraph.ArtinGaloisNs1000CardEq398
public import Proofs.ArtinGalois.ArtinGaloisNs1000PrimeSpectrumLog
public import Proofs.ArtinGalois.ArtinGaloisNs1000MatrixLinear792
public import Proofs.ArtinGalois.ArtinGaloisNs1000Matrix584
public import Proofs.CoreArithmetic.ArtinGaloisNs1000CoreArithmeticLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2760

open ArtinDedekindLSeries ArtinDedekindLSeries.ArtinGaloisNs38

theorem convex_measure_le_lem_2342 {A x η : ℝ} (hA : 0 ≤ A) (hx : (2 : ℝ) ^ 11 ≤ x) (hη : η ≤ x ^ (-(2 * A + 8))) :
    η ≤ 1 / (2 : ℝ) ^ combinatoricsGraphDef_260 A x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hg := ArtinGaloisNs1000.core_arithmetic_le_lem_5962 hA hx1
  have h1 : (2 : ℝ) ^ combinatoricsGraphDef_260 A x ≤ x ^ (2 * A + 8) := by
    have e : x ^ (2 * A + 8) = x * x ^ (2 * A + 7) := by
      rw [show (2 * A + 8 : ℝ) = 1 + (2 * A + 7) by ring, Real.rpow_add hx0, Real.rpow_one]
    rw [e]
    exact le_trans hg (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _))
  rw [Real.rpow_neg hx0.le] at hη
  rw [one_div]
  exact le_trans hη (inv_anti₀ (by positivity) h1)

theorem matrix_linear_prop_of_poly_inj_lem {x A aQ c₀ P m G : ℝ} (hx : 2 ≤ x) (hc₀ : 0 ≤ c₀)
    (hP : P ≤ x ^ aQ) (hm0 : 0 ≤ m) (hm : m ≤ 51 * x) (h_ne_zero_hyp_1506 : 0 ≤ G) (hG : G ≤ 2 ^ 11 * x ^ (2 * A + 7)) :
    P * m * G ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self _)
  have h2 : (2 : ℝ) ^ 17 ≤ x ^ (17 : ℝ) := by
    rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hx 17
  have h3 : 1 ≤ x ^ (3 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ (3 * c₀) * x ^ (17 : ℝ) * (x ^ |aQ| * x ^ (1 : ℝ) * x ^ (2 * A + 7)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  rw [e, Real.rpow_one]
  have hu : 0 ≤ x ^ |aQ| * x * x ^ (2 * A + 7) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) hx0.le) (Real.rpow_nonneg hx0.le _)
  have primeSpectrumIdealPrimeDef : (51 * 2 ^ 11 : ℝ) ≤ x ^ (3 * c₀) * x ^ (17 : ℝ) := by
    have := mul_le_mul h3 h2 (by norm_num) (Real.rpow_nonneg hx0.le _)
    linarith
  calc P * m * G ≤ x ^ |aQ| * (51 * x) * (2 ^ 11 * x ^ (2 * A + 7)) :=
        mul_le_mul (mul_le_mul (le_trans hP h1) hm hm0 (Real.rpow_nonneg hx0.le _)) hG h_ne_zero_hyp_1506
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith))
    _ = (51 * 2 ^ 11) * (x ^ |aQ| * x * x ^ (2 * A + 7)) := by ring
    _ ≤ (x ^ (3 * c₀) * x ^ (17 : ℝ)) * (x ^ |aQ| * x * x ^ (2 * A + 7)) :=
        mul_le_mul_of_nonneg_right primeSpectrumIdealPrimeDef hu

theorem abs_le_lem_1442 {x c₀ aQ A : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) {N n M : ℕ} (hN : 1 ≤ N)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hP : ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ) :
    (x ^ c₀) ^ 3 / (card_le_lem_296 N n M : ℝ) ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have hP0 : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by linarith
  have ha : (card_le_lem_296 N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold card_le_lem_296; exact Real.coe_toNNReal _ (Real.rpow_nonneg hP0.le _)
  have ha' : ((N * n * M : ℕ) : ℝ)⁻¹ ≤ (card_le_lem_296 N n M : ℝ) := by
    rw [ha, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have h_card_lt_hyp_24 : 0 < (card_le_lem_296 N n M : ℝ) := lt_of_lt_of_le (inv_pos.2 hP0) ha'
  have hPa : 1 ≤ ((N * n * M : ℕ) : ℝ) * (card_le_lem_296 N n M : ℝ) := by
    calc (1 : ℝ) = ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ := (mul_inv_cancel₀ hP0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ha' hP0.le
  have hS : 0 ≤ (x ^ c₀) ^ 3 := pow_nonneg (Real.rpow_nonneg hx0.le _) 3
  have hE : 0 ≤ x ^ |aQ| := Real.rpow_nonneg hx0.le _
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx (le_abs_self _)
  have h2 : 1 ≤ x ^ (2 * A + 25) := Real.one_le_rpow hx (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ c₀ * x ^ c₀ * x ^ c₀ * x ^ |aQ| * x ^ (2 * A + 25) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have hQ : ((N * n * M : ℕ) : ℝ) * (card_le_lem_296 N n M : ℝ) ≤ x ^ |aQ| * x ^ (2 * A + 25) * (card_le_lem_296 N n M : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ h_card_lt_hyp_24.le
    calc ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| := le_trans hP h1
      _ = x ^ |aQ| * 1 := (mul_one _).symm
      _ ≤ x ^ |aQ| * x ^ (2 * A + 25) := mul_le_mul_of_nonneg_left h2 hE
  rw [e, div_le_iff₀ h_card_lt_hyp_24]
  calc (x ^ c₀) ^ 3 = (x ^ c₀) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (x ^ c₀) ^ 3 * (((N * n * M : ℕ) : ℝ) * (card_le_lem_296 N n M : ℝ)) := mul_le_mul_of_nonneg_left hPa hS
    _ ≤ (x ^ c₀) ^ 3 * (x ^ |aQ| * x ^ (2 * A + 25) * (card_le_lem_296 N n M : ℝ)) := mul_le_mul_of_nonneg_left hQ hS
    _ = _ := by ring

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2760

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs408.mono {w : CombinatoricsGraphNs232 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : CoreArithmeticNs3364} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (h : ArtinGaloisNs408 w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    ArtinGaloisNs408 w J R' D' ε' := fun X hX =>
  AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono w (h X hX) hR hD (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))

def logSumDef_26 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C h_lt_hyp_1122 x : ℝ) : ℝ :=
  h * (∑ α : Fin N × Fin n × Fin M, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) η n 0 (artinGaloisDef_898 β₀ η)) *
      Real.log q₃ + (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + h_lt_hyp_1122 * Real.log x)

def sumDef_344 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x β₀ : ℝ) (τ : L ≃ₐ[ℚ] L) : ℝ :=
  ∑ ν : Fin (cardDef_112 N n M g) ⊕ Fin (cardDef_24 N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
    AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (ArtinDedekindLSeries.IsAbsPropPred20 L (artinGaloisDef_1032 f g) (artinGaloisDef_1230 f g η x) τ ν τ')) η n 0 (artinGaloisDef_898 β₀ η)

def cardDef (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C h_lt_hyp_1122 x S ν h_step_hyp_42936 : ℝ) : ℝ :=
  logDef_66 (Fintype.card (L ≃ₐ[ℚ] L)) n (card_le_lem_296 N n M) (logSumDef_26 (n := n) (M := M) f h η β₀ q₃ C h_lt_hyp_1122 x) S h ν (IsArtinGaloisNePred22 w₀ ϖ)
    (artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n h_step_hyp_42936 S)

theorem artin_galois_le_lem_2828 (w₀ : CombinatoricsGraphNs232 L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (h_step_hyp_11720 : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) :
    ∃ c₁' C' : ℝ, 0 < c₁' ∧ ∀ ϑ : ℝ, 0 < ϑ → ∀ δ : ℝ, 0 < δ → ∃ h_lt_hyp_1122 : ℝ, 0 < h_lt_hyp_1122 ∧ ∀ A a aQ : ℝ, 0 ≤ A → ∃ h_exists_hyp_218 : ℝ, ∀ c₀ : ℝ,
    h_exists_hyp_218 ≤ c₀ → ∃ a' x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t)) → c₁ * n ≤ sumDef_292 β₀ η f →
    (1 ≤ cardDef_112 N n M (combinatoricsGraphDef_260 A x) ∧ (cardDef_24 N n M (combinatoricsGraphDef_260 A x) : ℝ) ≤ C' * cardDef_112 N n M (combinatoricsGraphDef_260 A x) ∧
      ((cardDef_112 N n M (combinatoricsGraphDef_260 A x) + cardDef_24 N n M (combinatoricsGraphDef_260 A x) : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (artinGaloisDef_1032 (n := n) (M := M) f (combinatoricsGraphDef_260 A x) t)) ∧ (∀ t b, IsArtinGaloisNeZeroPred36 β₀ η n (artinGaloisDef_1230 (n := n) (M := M) f (combinatoricsGraphDef_260 A x) η x t b)) ∧
      c₁' * n ≤ sumDef_292 β₀ η (artinGaloisDef_1032 (n := n) (M := M) f (combinatoricsGraphDef_260 A x))) ∧
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ q q₃ : ℕ, x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 → x ^ 2 ≤ Real.log q₃ →
    Real.log q₃ ≤ Real.log q + sum_iff_lem w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ τ : L ≃ₐ[ℚ] L,
      (x ^ (-(3 * A + 12)) ≤ 1 ∧ 0 ≤ logSumDef_26 (n := n) (M := M) f h η β₀ q₃ C h_lt_hyp_1122 x ∧
        logSumDef_26 (n := n) (M := M) f h η β₀ q₃ C h_lt_hyp_1122 x ≤ h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ combinatoricsGraphDef_260 A x * (artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) +
          3 * combinatoricsGraphDef_260 A x / x ^ c₀) ≤ 1 ∧
        cardDef w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_lt_hyp_1122 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) + combinatoricsGraphDef_260 A x * (x ^ c₀) ^ 46 ≤
          h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ combinatoricsGraphDef_260 A x / (64 * n) * (cardDef w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_lt_hyp_1122 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) +
          combinatoricsGraphDef_260 A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀)) ∧
      (x ^ c₀) ^ 3 / card_le_lem_296 N n M ≤ x ^ a' ∧
      artinGaloisDef_254 (combinatoricsGraphDef_260 A x) (64 * n) (card_le_lem_296 N n M) (cardDef w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_lt_hyp_1122 x (x ^ c₀) ν (x ^ (-(3 * A + 12))))
          (x ^ c₀) ≤
        h * sumDef_344 (n := n) (M := M) f (combinatoricsGraphDef_260 A x) η x β₀ τ * Real.log q + cardDef_112 N n M (combinatoricsGraphDef_260 A x) * h * n ^ 2 *
          (C' * Real.log n + δ * Real.log x) ∧
      artinGaloisDef_1186 (combinatoricsGraphDef_260 A x) (64 * n) (card_le_lem_296 N n M) (artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀))
          (x ^ c₀) (Real.sqrt (N * n * M * (core_arithmetic_le_lem_14 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (cardDef_112 N n M (combinatoricsGraphDef_260 A x) + cardDef_24 N n M (combinatoricsGraphDef_260 A x)) ≤ x ^ (-A) := by
  have hd : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hdR : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
  have abs_eq_lem_1044 : 0 ≤ sum_iff_lem w₀ ϖ := by
    unfold sum_iff_lem
    have := Real.log_nonneg (show (1 : ℝ) ≤ max (IsArtinGaloisNePred12 w₀ ϖ) 4 from le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hs : 1 ≤ |C| + sum_iff_lem w₀ ϖ + |IsArtinGaloisNePred22 w₀ ϖ| + 1 := by
    have := abs_nonneg C; have := abs_nonneg (IsArtinGaloisNePred22 w₀ ϖ); linarith
  have hC' : (60 : ℝ) ≤ 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + sum_iff_lem w₀ ϖ + |IsArtinGaloisNePred22 w₀ ϖ| + 1) := by
    have := mul_le_mul hdR hs zero_le_one (by linarith)
    nlinarith
  refine ⟨c₁ ^ 2 / (4 * β₀), 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + sum_iff_lem w₀ ϖ + |IsArtinGaloisNePred22 w₀ ϖ| + 1),
    div_pos (pow_pos hc₁ 2) (by linarith), ?_⟩
  intro ϑ val_fld_2606 δ hδ
  refine ⟨δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)), div_pos hδ (by linarith), ?_⟩
  intro A a aQ hA
  refine ⟨2 * A + |aQ| + 20, ?_⟩
  intro c₀ hc₀
  have h_le_hyp_10350 : 0 ≤ c₀ := by have := abs_nonneg aQ; linarith
  obtain ⟨x₁, hx₁⟩ := ArtinGaloisNs1000.matrixLinearDef_792 w₀ ϖ hβ₀ h_step_hyp_11720 C val_fld_2606 hδ hA hc₀
  obtain ⟨x₃, hx₃⟩ := ArtinGaloisNs1000.matrixDef_584 w₀ ϖ hβ₀ h_step_hyp_11720 hc₁ C hδ hA hc₀
  obtain ⟨x₄, h_dvd_hyp_48⟩ := ArtinGaloisNs1000.core_arithmetic_prop_of_log_lem_18 hA hc₀ (Fintype.card (L ≃ₐ[ℚ] L)) hd
  refine ⟨3 * c₀ + |aQ| + 2 * A + 25, max (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11)), ?_⟩
  intro x hx η h_le_hyp_5626 h_step_hyp_22602 n hn h_step_hyp_41888 hnx N M f hN hM h_le_hyp_9308 h_le_hyp_860 h_sum_hyp_258
  have hm1 := le_max_left x₁ x₃
  have matrix_linear_eq_zero_lem_508 := le_max_right x₁ x₃
  have prop_fld_212 := le_max_left x₄ ((2 : ℝ) ^ 11)
  have h_le_hyp_3382 := le_max_right x₄ ((2 : ℝ) ^ 11)
  have h_dvd_hyp_100 := le_max_left (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have h_le_hyp_12986 := le_max_right (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have h_eq_hyp_6694 : x₁ ≤ x := by linarith
  have h_le_hyp_7680 : x₃ ≤ x := by linarith
  have h_le_hyp_248 : x₄ ≤ x := by linarith
  have hx2 : (2 : ℝ) ^ 11 ≤ x := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx2
  have hxt : (2 : ℝ) ≤ x := le_trans (by norm_num) hx2
  have hg : 10 ≤ combinatoricsGraphDef_260 A x := ArtinGaloisNs1000.log_le_lem_1046 A x
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_le_hyp_5626
  have h_eq_hyp_2760 : η ≤ 1 / (2 : ℝ) ^ combinatoricsGraphDef_260 A x := ArtinGaloisNs2760.convex_measure_le_lem_2342 hA hx2 h_step_hyp_22602
  have h_le_hyp_7742 : η ≤ 1 / 100 := by
    have h_step_hyp_48100 : (2 : ℝ) ^ 10 ≤ 2 ^ combinatoricsGraphDef_260 A x := pow_le_pow_right₀ (by norm_num) hg
    have h_step_hyp_13094 := one_div_le_one_div_of_le (by norm_num) h_step_hyp_48100
    have h12 : (1 : ℝ) / 2 ^ 10 ≤ 1 / 100 := by norm_num
    linarith
  have h_step_hyp_45944 : (n : ℝ) ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (0.9 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_step_hyp_46810 := ArtinGaloisNs1000.combinatorics_graph_eq_lem_2112 N n M (combinatoricsGraphDef_260 A x)
  have hB := ArtinGaloisNs1000.combinatorics_graph_le_lem_1220 N n M hn hg
  have hK := ArtinGaloisNs1000.combinatorics_graph_le_lem_1868 hN hn hM hg
  have h_discr_finrank_eq_hyp_2 : (cardDef_24 N n M (combinatoricsGraphDef_260 A x) : ℝ) ≤ 60 * cardDef_112 N n M (combinatoricsGraphDef_260 A x) := by exact_mod_cast hB
  have h_le_hyp_3238 : ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      ∑ α : Fin N × Fin n × Fin M, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) η n 0 (artinGaloisDef_898 β₀ η) := by
    refine le_trans (ArtinGaloisNs1000.sum_mem_lem_1348 f h_le_hyp_860 hβ₀ h_lt_hyp_1032 hN hn hM hc₁.le h_sum_hyp_258) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ =>
      ArtinGaloisNs1000.sum_le_lem_160 h_lt_hyp_1032 fun k => le_trans (Nat.sub_le _ _) ((h_le_hyp_860 α.1).1 k)
  have h_sum_eq_hyp_36 : (∑ α : Fin N × Fin n × Fin M, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) η n 0
      (artinGaloisDef_898 β₀ η)) ≤ ((N * n * M : ℕ) : ℝ) * n := by
    calc _ ≤ ∑ _α : Fin N × Fin n × Fin M, (n : ℝ) :=
          Finset.sum_le_sum fun α _ => ArtinGaloisNs1000.artin_galois_le_lem_3694 _ hβ₀ h_step_hyp_11720 h_lt_hyp_1032 h_le_hyp_7742 n
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have h_prod_ne_zero_hyp_6 : 0 ≤ ∑ α : Fin N × Fin n × Fin M,
      AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) η n 0 (artinGaloisDef_898 β₀ η) :=
    le_trans (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by linarith))) h_le_hyp_3238
  have h_card_hyp_132 : ((cardDef_112 N n M (combinatoricsGraphDef_260 A x) + cardDef_24 N n M (combinatoricsGraphDef_260 A x) : ℕ) : ℝ) ≤
      x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
    rw [h_step_hyp_46810]
    have h_eq_hyp_2206 : ((core_arithmetic_le_lem_14 n : ℕ) : ℝ) = 50 * n := by unfold core_arithmetic_le_lem_14; push_cast; ring
    have e : ((N * n * M * ((core_arithmetic_le_lem_14 n + 1) * 2 ^ combinatoricsGraphDef_260 A x) : ℕ) : ℝ) =
        ((N * n * M : ℕ) : ℝ) * ((core_arithmetic_le_lem_14 n : ℝ) + 1) * (2 : ℝ) ^ combinatoricsGraphDef_260 A x := by push_cast; ring
    rw [e]
    exact ArtinGaloisNs2760.matrix_linear_prop_of_poly_inj_lem hxt h_le_hyp_10350 h_le_hyp_9308 (by positivity) (by rw [h_eq_hyp_2206]; linarith)
      (by positivity) (ArtinGaloisNs1000.core_arithmetic_le_lem_5962 hA hx1)
  refine ⟨⟨hK, le_trans h_discr_finrank_eq_hyp_2 (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _)), h_card_hyp_132,
    fun t => ArtinGaloisNs1000.combinatorics_graph_prop_lem_472 f _ h_le_hyp_860 t,
    fun t b => ArtinGaloisNs1000.combinatorics_graph_prop_lem_1444 f _ h_le_hyp_860 h_step_hyp_11720 h_lt_hyp_1032 h_eq_hyp_2760 hn h_step_hyp_45944 t b, ?_⟩, ?_⟩
  · have := ArtinGaloisNs1000.combinatorics_graph_le_lem_972 (M := M) f h_le_hyp_860 hβ₀ h_lt_hyp_1032 hN hn hM hg hc₁.le h_sum_hyp_258
    calc c₁ ^ 2 / (4 * β₀) * n = c₁ ^ 2 * n / (4 * β₀) := by ring
      _ ≤ _ := this
  intro h h_step_hyp_26740 h_step_hyp_5218 q q₃ polynomial_rings_eq_lem_774 norm_le_lem_540 h_step_hyp_49038 h_step_hyp_36610 ν h_lt_hyp_468 hν τ
  have h_log_le_hyp_1186 : Real.log q₃ ≤ 2 * x ^ 2 + sum_iff_lem w₀ ϖ * n + Real.log x ^ 3 := by linarith
  obtain ⟨h_le_hyp_442, h_step_hyp_20558, h_step_hyp_16842⟩ := h_dvd_hyp_48 x h_le_hyp_248 n hn hnx N M hN hM h_le_hyp_9308
  have hS : 0 < x ^ c₀ := Real.rpow_pos_of_pos hx0 _
  have h_le_hyp_7368 : artinGaloisDef_388 (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) ≤ 1 := by
    have h2g : (1 : ℝ) ≤ 2 ^ combinatoricsGraphDef_260 A x := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ 3 * (combinatoricsGraphDef_260 A x : ℝ) / x ^ c₀ := div_nonneg (by positivity) hS.le
    exact le_trans (le_add_of_nonneg_right h3)
      (le_trans (le_mul_of_one_le_left (add_nonneg h_le_hyp_442 h3) h2g) h_step_hyp_20558)
  obtain ⟨h_step_hyp_1172, h_step_hyp_3190, h_step_hyp_1130, h_le_hyp_2794⟩ := hx₃ x h_le_hyp_7680 n hn hnx N M hN hM h_le_hyp_9308 _ h_le_hyp_3238 h_sum_eq_hyp_36 h h_step_hyp_26740 h_step_hyp_5218
    (Real.log q₃) h_step_hyp_49038 h_log_le_hyp_1186 ν h_lt_hyp_468 hν _ h_le_hyp_442 h_le_hyp_7368
  have h_le_hyp_12668 : ((N * n * M * ((core_arithmetic_le_lem_14 n + 1) * 2 ^ combinatoricsGraphDef_260 A x) : ℕ) : ℝ) ≤ 61 * (cardDef_112 N n M (combinatoricsGraphDef_260 A x) : ℝ) := by
    rw [← h_step_hyp_46810]; push_cast; linarith
  have h_cont_hyp_88 := ArtinGaloisNs1000.card_sum_le_lem_106 (M := M) f (combinatoricsGraphDef_260 A x) h_le_hyp_860 hβ₀ h_step_hyp_11720 h_lt_hyp_1032 h_eq_hyp_2760 hn h_step_hyp_45944 τ
  have hex := hx₁ x h_eq_hyp_6694 n hn h_step_hyp_41888 hnx N M hN hM h_le_hyp_9308 _ _ _ h_prod_ne_zero_hyp_6 h_sum_eq_hyp_36 h_le_hyp_12668 h_cont_hyp_88 h h_step_hyp_26740 h_step_hyp_5218
    (Real.log q) (Real.log q₃) polynomial_rings_eq_lem_774 norm_le_lem_540 h_step_hyp_49038 h_step_hyp_36610 ν h_lt_hyp_468 hν _ h_le_hyp_442 h_le_hyp_7368
  have matrix_linear_eq_zero_lem_110 : x ^ (-(3 * A + 12)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  refine ⟨⟨matrix_linear_eq_zero_lem_110, h_step_hyp_1172, h_step_hyp_3190, h_step_hyp_20558, h_step_hyp_1130, h_le_hyp_2794⟩, ArtinGaloisNs2760.abs_le_lem_1442 hx1 hA hN hn hM h_le_hyp_9308, hex, ?_⟩
  rw [← Nat.cast_add, h_step_hyp_46810]
  exact h_step_hyp_16842

end ArtinDedekindLSeries.ArtinGaloisNs38

