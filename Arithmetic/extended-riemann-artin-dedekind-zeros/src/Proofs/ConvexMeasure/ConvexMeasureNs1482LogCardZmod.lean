module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart108
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogExists26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1452ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1452

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem log_card_zmod_le_lem_18 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    IsTendstoEqPred20 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    0 ≤ lo → lo + (c + 30) * Real.log sc.T ≤ U → ∀ (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)) ∧ Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ZmodLogZmodStruct w sc q' (fun m μ => min (p α m μ) θ), AbsZmodStruct2 ζ) →
    ArtinGaloisMemNs2 sc p y lo U δ →
    ArtinGaloisMemNs2 sc (fun α m μ => p α m μ - θ) (card_prop_lem_8 θ y) lo (U - 10 * Real.log sc.T) (δ + 2 * tendstoDef sc 4 + 2 * tendstoDef sc 1) := by
  obtain ⟨c₀, hc₀⟩ := log_exists_lem_26
  refine ⟨c₀, ?_⟩
  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ h_le_hyp_15048 hlo y hex hcell h
  intro Q _ hQ hQl J'
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_step_hyp_9322 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
  have polynomial_rings_eq_lem_774 : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (q α)); exact_mod_cast this
  have absDef_164 := fun α => log_le_lem_1274 (c₀ := c₀) hT.1 h_le_hyp_15048 hlo
    (Nat.pos_of_ne_zero (NeZero.ne (Q α))) (hQl α).2
  choose q' Q₀ h_ne_zero_hyp_1986 hdvd h_mem_hyp_244 h_le_hyp_9168 h_eq_hyp_292 h_le_hyp_14684 h_step_hyp_45900 using absDef_164
  have h_step_hyp_49744 : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_step_hyp_9322 α]) (one_le_pow₀ val_fld_5822)) (h_le_hyp_14684 α)
  have h_step_hyp_50340 : ∀ α, (1 : ℝ) ≤ Q₀ α := fun α => (h_step_hyp_9322 α).trans (h_step_hyp_49744 α)
  haveI : ∀ α, NeZero (q' α) := fun α => ⟨Nat.pos_iff_ne_zero.1 (h_ne_zero_hyp_1986 α)⟩
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨by have := h_step_hyp_50340 α; intro h0; rw [h0] at this; norm_num at this⟩
  set AlgebraicNumbers : σ → ℕ := fun α => ⌈(Q₀ α : ℝ) * sc.T ^ 10⌉₊ with h_step_hyp_45798
  have hQb := fun α => log_le_lem_140 (h_step_hyp_50340 α) val_fld_5822 10
  have h_step_hyp_26724 : ∀ α, (1 : ℝ) ≤ AlgebraicNumbers α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (h_step_hyp_50340 α) (one_le_pow₀ val_fld_5822)) (hQb α).1
  haveI : ∀ α, NeZero (AlgebraicNumbers α) := fun α => ⟨by have := h_step_hyp_26724 α; intro h0; rw [h0] at this; norm_num at this⟩
  set IsValProdExistsPred : σ → ℕ := fun α => ⌈(AlgebraicNumbers α : ℝ) * sc.T ^ 10⌉₊ with h_step_hyp_27404
  have h_le_hyp_5894 := fun α => log_le_lem_140 (h_step_hyp_26724 α) val_fld_5822 10
  have h_le_hyp_10308 : ∀ α, (1 : ℝ) ≤ IsValProdExistsPred α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (h_step_hyp_26724 α) (one_le_pow₀ val_fld_5822)) (h_le_hyp_5894 α).1
  haveI : ∀ α, NeZero (IsValProdExistsPred α) := fun α => ⟨by have := h_le_hyp_10308 α; intro h0; rw [h0] at this; norm_num at this⟩
  have h_log_hyp_64 : ∀ α, lo ≤ Real.log (Q α) := fun α => (hQl α).1
  have h_log_le_hyp_76 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_log_hyp_64 α).trans (Real.log_le_log (by linarith [h_step_hyp_9322 α]) (h_step_hyp_49744 α))
  have h_step_hyp_58186 : ∀ α, (Q₀ α : ℝ) ≤ AlgebraicNumbers α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_step_hyp_50340 α]) (one_le_pow₀ val_fld_5822)) (hQb α).1
  have h_step_hyp_36748 : ∀ α, (AlgebraicNumbers α : ℝ) ≤ IsValProdExistsPred α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_step_hyp_26724 α]) (one_le_pow₀ val_fld_5822)) (h_le_hyp_5894 α).1
  have h_log_le_hyp_816 : ∀ α, lo ≤ Real.log (AlgebraicNumbers α) := fun α =>
    (h_log_le_hyp_76 α).trans (Real.log_le_log (by linarith [h_step_hyp_50340 α]) (h_step_hyp_58186 α))
  have h_log_hyp_502 : ∀ α, lo ≤ Real.log (IsValProdExistsPred α) := fun α =>
    (h_log_le_hyp_816 α).trans (Real.log_le_log (by linarith [h_step_hyp_26724 α]) (h_step_hyp_36748 α))
  have val_fld_5668 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le val_fld_2864]
    refine le_trans (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) (le_trans ?_ hT.1)
    exact le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h_log_le_hyp_304 : lo + 1 ≤ U + 30 * Real.log sc.T := by
    have := mul_nonneg (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀) hL
    nlinarith
  have h_log_hyp_80 : ∀ α, Real.log (AlgebraicNumbers α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (hQb α).2; have := h_step_hyp_45900 α; push_cast at *; linarith
  have h_log_hyp_428 : ∀ α, Real.log (IsValProdExistsPred α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (h_le_hyp_5894 α).2; have := (hQb α).2; have := h_step_hyp_45900 α; push_cast at *; linarith
  have h_step_hyp_4534 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := hQ
  have h_step_hyp_39740 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (h_step_hyp_4534 α).trans (h_step_hyp_49744 α)
  have h_step_hyp_56462 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ AlgebraicNumbers α := fun α => (h_step_hyp_39740 α).trans (h_step_hyp_58186 α)
  have h_le_hyp_14588 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ IsValProdExistsPred α := fun α => (h_step_hyp_56462 α).trans (h_step_hyp_36748 α)
  have e0 := hex Q₀ h_step_hyp_39740 (fun α => ⟨h_log_le_hyp_76 α, by linarith [h_step_hyp_45900 α]⟩)
  have artin_galois_le_lem_2990 := hex AlgebraicNumbers h_step_hyp_56462 (fun α => ⟨h_log_le_hyp_816 α, h_log_hyp_80 α⟩)
  have e2 := hex IsValProdExistsPred h_le_hyp_14588 (fun α => ⟨h_log_hyp_502 α, h_log_hyp_428 α⟩)
  have J₀ : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (p α) := fun α => Classical.choice (e0 α).1
  have J₀' : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (fun m μ => p α m μ - θ) := fun α => Classical.choice (e0 α).2.2.1
  have h_log_hyp_520 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_step_hyp_45900 α]
  have h_eq_hyp_4572 : ∀ α, MatrixLinearExpansionNs (card_prop_lem_8 θ (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) (J₀' α).toArtinGaloisNs814.toConvexMeasureNs1988 (tendstoDef sc 4) := fun α => by
    obtain ⟨h_step_hyp_2982, -, h_step_hyp_26596⟩ := convex_measure_eq_of_log_lem_16 hT (h_log_hyp_520 α) (Classical.choice (e0 α).2.2.2)
    exact hc₀ hT hθ (hdvd α) (h_eq_hyp_292 α) (by push_cast; exact (hQb α).1) (by linarith [h_log_hyp_80 α])
      (artin_galois_le_lem_2990 α).1 (artin_galois_le_lem_2990 α).2.1 (artin_galois_le_lem_2990 α).2.2.1 (hcell (q' α) (h_mem_hyp_244 α) (by linarith [h_le_hyp_9168 α, h_log_le_hyp_304]) α)
      (Q₂ := IsValProdExistsPred α) (by push_cast; exact (h_le_hyp_5894 α).1) (by linarith [h_log_hyp_428 α]) (e2 α).1 (e2 α).2.1
      (artin_galois_le_lem_2990 α).2.2.2 ⟨h_step_hyp_2982, h_step_hyp_26596⟩ (e0 α).2.1 (J₀ α) (J₀' α)
  have matrix_linear_eq_lem_9940 : 0 ≤ tendstoDef sc 4 := Real.rpow_nonneg (le_of_lt val_fld_2864) _
  have h₀ := convex_measure_prop_lem_472 (convex_measure_prop_lem_1688 (h Q₀ h_step_hyp_39740 (fun α => ⟨h_log_le_hyp_76 α, by linarith [h_step_hyp_45900 α]⟩) J₀) θ)
    (card_eq_lem_636 matrix_linear_eq_lem_9940 J₀ J₀' h_eq_hyp_4572)
  have h₀' : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀' α).toArtinGaloisNs814.toConvexMeasureNs1988) (card_prop_lem_8 θ y)
      ((δ + 2 * tendstoDef sc 4) * √(Fintype.card σ)) := polynomial_rings_prop_lem_1776 h₀ (le_of_eq (by ring))
  have hq4 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by linarith [polynomial_rings_eq_lem_774 α])) (h_step_hyp_4534 α)
  refine polynomial_rings_prop_lem_1776 (computable_abs_le_lem hT hσ (card_prop_lem_8 θ y) h_log_hyp_520 J₀' h₀' hq4 h_le_hyp_14684 J') (le_of_eq ?_)
  ring

theorem convex_measure_eq_of_log_card_lem_20 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (c : ℝ≥0) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)))
    (h : ArtinGaloisMemNs2 sc p y lo U δ) :
    ArtinGaloisMemNs2 sc (fun α => c • p α) (ConvexMeasureNs1988.smul c y) lo U (c * δ + (1 + c) * tendstoDef sc 1) := by
  intro Q _ hQ hQl J'
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQ (fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩) α)
  have h1 := convex_measure_eq_lem_1682 (h Q hQ hQl J) c
  have h2 := convex_measure_prop_lem_472 h1 (card_eq_lem_188 c J J')
  refine polynomial_rings_prop_lem_1776 h2 ?_
  have hs := convex_measure_le_lem_1084 hT
  have hc : (0 : ℝ) ≤ c := c.2
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.polynomial_rings_lt_lem_40) (by linarith))]
  have key : 2 * ((1 + (c : ℝ)) * (10 * √(sc.e * sc.T))) ≤ (1 + c) * tendstoDef sc 1 := by nlinarith [Real.sqrt_nonneg (sc.e * sc.T)]
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem convex_measure_prop_of_zmod_lem_88 {Θ : Type} [Fintype Θ] (ρ : ℝ≥0) (φ : (∀ α, ZMod (q α)) → Θ)
    (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (h : ArtinGaloisMemNs2 sc p y lo U δ) : ArtinGaloisMemNs2 sc p (convex_measure_prop_lem_130 ρ φ y) lo U δ := by
  intro Q _ hQ hQl J
  have h1 := convex_measure_prop_lem_6 (h Q hQ hQl J) (convex_measure_prop_lem_130 ρ φ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (∀ α, ZMod (q α))))
  refine ⟨h1.1, fun A X h_log_hyp_334 => ?_⟩
  have h2 := h1.2 A X h_log_hyp_334
  simpa [PolynomialRingsNs52.add, ConvexMeasureNs1988.convexMeasureDef_800, convex_measure_prop_lem_130, PolynomialRingsNs52.mvpoly_poly_eq_lem_20, CoreArithmeticNs3666.convex_measure_eq_lem_2438] using h2

theorem convex_measure_prop_of_log_card_lem_42 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} {δ' : ℝ}
    (y y' : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p' α)))
    (h : ArtinGaloisMemNs2 sc p y lo U δ) (h' : ArtinGaloisMemNs2 sc p' y' lo U δ') :
    ArtinGaloisMemNs2 sc (p + p') (add y y') lo U (δ + δ' + tendstoDef sc 1) := by
  intro Q _ hQ hQl val_fld_1388
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_356 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ h_log_le_hyp_356 α).1
  have J' : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p' α) := fun α => Classical.choice (hex Q hQ h_log_le_hyp_356 α).2
  have h1 := core_arithmetic_le_lem_86 (h Q hQ hQl J) (h' Q hQ hQl J')
  have h2 := convex_measure_prop_lem_472 h1 (card_eq_lem_114 J J' val_fld_1388)
  refine polynomial_rings_prop_lem_1776 h2 ?_
  have hs := convex_measure_le_lem_1084 hT
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.polynomial_rings_lt_lem_40) (by linarith))]
  have key : 2 * (30 * √(sc.e * sc.T)) ≤ tendstoDef sc 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem log_card_zmod_le_lem_12 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    IsTendstoEqPred20 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    lo + (c + 30) * Real.log sc.T ≤ U → ((c : ℝ) + 30) * Real.log sc.T ≤ U → ∀ (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)) ∧ Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ZmodLogZmodStruct w sc q' (fun m μ => min (p α m μ) θ), AbsZmodStruct2 ζ) →
    ArtinGaloisMemNs2 sc p y lo U δ →
    ArtinGaloisMemNs2 sc (fun α m μ => p α m μ - θ) (card_prop_lem_8 θ y) lo (U - 10 * Real.log sc.T) (δ + 3 * tendstoDef sc 4) := by
  obtain ⟨c, hc⟩ := log_card_zmod_le_lem_18
  refine ⟨c, ?_⟩

  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ hlo hcU y hex hcell h
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have h_step_hyp_56588 : lo ≤ max lo 0 := le_max_left _ _
  have h0 : 0 ≤ max lo 0 := le_max_right _ _
  have h_step_hyp_11530 : max lo 0 + (c + 30) * Real.log sc.T ≤ U := by
    rcases max_cases lo 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have hex' : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)) ∧ Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) :=
    fun Q _ hQ hQl => hex Q hQ fun α => ⟨h_step_hyp_56588.trans (hQl α).1, (hQl α).2⟩
  have h_card_le_hyp_146 : ∀ (q' : ℕ) [NeZero q'], max lo 0 ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ZmodLogZmodStruct w sc q' (fun m μ => min (p α m μ) θ), AbsZmodStruct2 ζ :=
    fun q' _ h1 h2 => hcell q' (h_step_hyp_56588.trans h1) h2
  have h' : ArtinGaloisMemNs2 sc p y (max lo 0) U δ :=
    fun Q _ hQ hQl J => h Q hQ (fun α => ⟨h_step_hyp_56588.trans (hQl α).1, (hQl α).2⟩) J
  intro Q _ hQ hQl J'
  have h_log_le_hyp_356 : ∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => by
    have h_step_hyp_9322 : (1 : ℝ) ≤ Q α := by
      have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
    exact ⟨max_le (hQl α).1 (Real.log_nonneg h_step_hyp_9322), (hQl α).2⟩
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_norm_lt_hyp_22 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hx : (2 : ℝ) ≤ sc.T ^ (26 / 81 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h4 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 < 2 ^ 4 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt val_fld_2864) _) (by norm_num)
    have h5 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 = sc.T ^ (104 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt val_fld_2864)]; norm_num
    have core_arithmetic_eq_lem_23628 : sc.T ≤ sc.T ^ (104 / 81 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 : ℝ) ≤ 104 / 81 by norm_num)
      simpa using this
    rw [h5] at h4
    linarith
  have h_step_hyp_27294 : 2 * tendstoDef sc 1 ≤ tendstoDef sc 4 := by
    have hsplit : tendstoDef sc 4 = tendstoDef sc 1 * sc.T ^ (26 / 81 : ℝ) := by
      unfold tendstoDef
      rw [← Real.rpow_add val_fld_2864]; norm_num
    have he : 0 ≤ tendstoDef sc 1 := Real.rpow_nonneg (le_of_lt val_fld_2864) _
    rw [hsplit]; nlinarith
  refine polynomial_rings_prop_lem_1776 (hc hT hσ hU hθ h0 h_step_hyp_11530 y hex' h_card_le_hyp_146 h' Q hQ h_log_le_hyp_356 J') ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end ArtinDedekindLSeries.ConvexMeasureNs1482
