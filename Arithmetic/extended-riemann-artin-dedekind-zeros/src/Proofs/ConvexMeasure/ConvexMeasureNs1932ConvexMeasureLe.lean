module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
import Proofs.ConvexMeasure.ConvexMeasureNs1060ZmodEq946
import Proofs.ConvexMeasure.ConvexMeasureNs1060PiZmodEq1066
import Proofs.ConvexMeasure.ConvexMeasureNs1060CardEq186
import Proofs.ConvexMeasure.ConvexMeasureNs1060ZmodEq580
import Proofs.ConvexMeasure.ConvexMeasureNs2234CardZmodEq
import Proofs.ConvexMeasure.ConvexMeasureNs2092ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1932

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem convex_measure_le_lem_3378 (hT : IsTendstoEqPred20 sc) : 4 * tendstoDef sc 1 + 2 * tendstoDef sc 3 ≤ tendstoDef sc 4 := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_2864
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  set u : ℝ := sc.T ^ (1 / 81 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow val_fld_5822 (by norm_num)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 81) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]
    congr 1
    ring
  have e1 : tendstoDef sc 1 = (u ^ 27)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold tendstoDef
    norm_num
  have matrix_linear_eq_lem_9940 : tendstoDef sc 3 = (u ^ 3)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold tendstoDef
    norm_num
  have matrix_linear_eq_lem_662 : tendstoDef sc 4 = (u ^ 1)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold tendstoDef
    norm_num
  have h_step_hyp_98 : sc.T = u ^ 81 := by
    rw [← deriv_coeff_nat_deg_le_lem_6]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 81 ≤ 3 ^ 81 := pow_le_pow_left₀ (by linarith) hlt.le 81
    have h3 : (3 : ℝ) ^ 81 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_step_hyp_26376 : sc.T < sc.T :=
      calc sc.T = u ^ 81 := h_step_hyp_98
        _ ≤ 3 ^ 81 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := val_fld_2864
    exact lt_irrefl _ h_step_hyp_26376
  rw [e1, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, ← inv_pow, ← inv_pow, ← inv_pow]
  set v : ℝ := u⁻¹ with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : 0 ≤ v := by positivity
  have h_log_le_hyp_782 : v ≤ 1 / 3 := by
    rw [core_arithmetic_eq_lem_15176]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hv1 : v ≤ 1 := by linarith
  have h_eq_hyp_3496 : v ^ 27 ≤ v ^ 3 := pow_le_pow_of_le_one abs_sum_le_lem_246 hv1 (by norm_num)
  have matrix_linear_eq_lem_4296 : v ^ 2 ≤ 1 / 9 := by nlinarith
  have h_le_hyp_12312 : v ^ 3 ≤ v / 9 := by
    have := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_4296 abs_sum_le_lem_246
    rw [pow_succ]
    linarith
  rw [pow_one]
  linarith

theorem core_arithmetic_le_lem_1234 (hT : IsTendstoEqPred20 sc) {δ : ℝ}
    (h0 : 0 ≤ (δ + (tendstoDef sc 1 + 2 * tendstoDef sc 3)) / √2 + 2 * tendstoDef sc 1) :
    (δ + (tendstoDef sc 1 + 2 * tendstoDef sc 3)) / √2 + 2 * tendstoDef sc 1 ≤ δ + tendstoDef sc 4 := by
  have hk := convex_measure_le_lem_3378 hT
  have det_eq_lem_132 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : 1 ≤ √2 := by nlinarith
  have h_eq_hyp_1452 : √2 ≤ 3 / 2 := by nlinarith
  set x : ℝ := δ + (tendstoDef sc 1 + 2 * tendstoDef sc 3) with hx
  set z : ℝ := x / √2 with hz
  have hxz : x = z * √2 := by rw [hz]; field_simp
  have h_log_height_finrank_le_hyp : -(2 * tendstoDef sc 1) ≤ z := by linarith
  have hm : -(2 * tendstoDef sc 1) * (√2 - 1) ≤ z * (√2 - 1) := mul_le_mul_of_nonneg_right h_log_height_finrank_le_hyp (by linarith)
  have he1 : 0 ≤ tendstoDef sc 1 := by
    unfold tendstoDef
    exact Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hm' : -(tendstoDef sc 1) ≤ -(2 * tendstoDef sc 1) * (√2 - 1) := by nlinarith
  have hδ : δ = z * √2 - (tendstoDef sc 1 + 2 * tendstoDef sc 3) := by linarith
  rw [hδ]
  nlinarith

instance h_step_hyp_27012 {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem convex_measure_prop_of_log_card_lem_78 {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : IsTendstoEqPred20 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (h_ne_zero_hyp_2022 : (sc.T)⁻¹ ≤ θ) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (h_mem_hyp_3974 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (h : ArtinGaloisMemNs2 sc p y lo U δ) :
    ArtinGaloisMemNs2 sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ)
      (tensorLiouvilleDef_10 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (MatrixLinearNs370.convex_measure_eq_lem_4216 _)
        (card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y))))) lo
      (U - 10 * Real.log sc.T) (δ + tendstoDef sc 4) := by
  intro MatrixLinearNs972 _ h_step_hyp_45786 h_log_le_hyp_1220 J
  classical
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have val_fld_1524 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_le_hyp_13204 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_eq_hyp_1590 : 0 ≤ tendstoDef sc 3 := Real.rpow_nonneg (le_trans (by positivity) val_fld_2864) _
  obtain ⟨K, hK0, h_abs_le_hyp_20, h_log_abs_le_hyp_24⟩ := ConvexMeasureNs2092.abs_sum_le_of_matrix_lem_20 hT
  obtain ⟨Q₀, Q', h_ne_zero_hyp_1296, h_lt_hyp_2238, hM⟩ := ConvexMeasureNs2092.convex_measure_lt_of_log_lem hT hq h_mem_hyp_3974 MatrixLinearNs972 h_step_hyp_45786 h_log_le_hyp_1220
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_ne_zero_hyp_1296 α).ne'⟩
  haveI : ∀ α, NeZero (Q' α) := fun α => ⟨(h_lt_hyp_2238 α).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K) := fun α => ⟨(Nat.mul_pos (h_ne_zero_hyp_1296 α) hK0).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K * K) := fun α => ⟨(Nat.mul_pos (Nat.mul_pos (h_ne_zero_hyp_1296 α) hK0) hK0).ne'⟩
  have hlm : ∀ a b : ℕ, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b :=
    fun a b ha hb => by
      push_cast
      exact Real.log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne'
  have hK1 : (1 : ℝ) ≤ K := le_trans h_ne_zero_hyp_2010 h_abs_le_hyp_20
  have h_eq_hyp_1922 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.1.trans hUT
  have h_det_hyp_44 : ∀ α, Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.2.2.2.1.trans hUT
  have hlc : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K := fun α => hlm _ _ (h_ne_zero_hyp_1296 α) hK0
  have h_log_hyp_330 : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K + Real.log K := fun α => by
    rw [hlm _ _ (Nat.mul_pos (h_ne_zero_hyp_1296 α) hK0) hK0, hlc]
  have h_log_hyp_306 : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [hlc]
    linarith [(hM α).2.2.1]
  have h_log_le_hyp_482 : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [h_log_hyp_330]
    linarith [(hM α).2.2.1]
  have h_step_hyp_52468 : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left h_abs_le_hyp_20 (Nat.cast_nonneg _)
  have h_step_hyp_31494 : ∀ α, ((Q₀ α * K : ℕ) : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left h_abs_le_hyp_20 (by positivity)
  have h_step_hyp_38112 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α =>
    (hM α).1.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) (h_step_hyp_52468 α))
  have h_step_hyp_53934 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α =>
    (h_step_hyp_38112 α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) (h_step_hyp_31494 α))
  have h_eq_hyp_7438 := hex Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, by linarith [(hM α).2.2.1]⟩)
  have h_eq_hyp_8234 := hex Q' (fun α => (hM α).2.2.2.1) (fun α => ⟨(hM α).2.2.2.2.1, by linarith [(hM α).2.2.2.2.2.1]⟩)
  have h_eq_hyp_6996 := hex (fun α => Q₀ α * K) h_step_hyp_38112 (fun α => ⟨by rw [hlc]; linarith [(hM α).2.1],
    by rw [hlc]; linarith [(hM α).2.2.1]⟩)
  have h_eq_hyp_1604 := hex (fun α => Q₀ α * K * K) h_step_hyp_53934 (fun α => ⟨by rw [h_log_hyp_330]; linarith [(hM α).2.1],
    by rw [h_log_hyp_330]; linarith [(hM α).2.2.1]⟩)
  choose ζ h_eq_hyp_6514 hζ using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (h_eq_hyp_7438 α).1.some
  choose h_step_hyp_55514 h_step_hyp_19858 h_step_hyp_7920 using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (h_eq_hyp_7438 α).2.1.some
  choose h_step_hyp_50368 h_step_hyp_37184 h_step_hyp_28466 using fun α => convex_measure_eq_of_log_lem_16 hT (h_det_hyp_44 α) (h_eq_hyp_8234 α).2.2.1.some
  choose h_step_hyp_38028 _ h_step_hyp_43496 using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (h_eq_hyp_7438 α).2.2.1.some
  choose h_step_hyp_44986 _ h_step_hyp_25536 using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (h_eq_hyp_7438 α).2.2.2.1.some
  choose h_step_hyp_16724 _ h_step_hyp_48780 using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (h_eq_hyp_7438 α).2.2.2.2.1.some
  choose h_step_hyp_49226 _ h_step_hyp_51512 using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (h_eq_hyp_7438 α).2.2.2.2.2.some
  have h1 := h Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, (hM α).2.2.1⟩) fun α => (h_eq_hyp_7438 α).1.some
  have h_le_hyp_12102 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α =>
    (hq α).trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010).trans (hM α).2.2.2.1)
  have h2 := ConvexMeasureNs1060.convex_measure_prop_of_log_card_lem_72 hT hσ h_log_hyp hq h_le_hyp_12102 θ (fun α => (h_eq_hyp_7438 α).1.some) y h1
  have h3 : MatrixLinearExpansionNs (card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd
      (IsZmodZmodPropPred26 θ Q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)))))
      (ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50368 α).toConvexMeasureNs1988)) (√(∑ _α : σ, tendstoDef sc 3 ^ 2)) :=
    ConvexMeasureNs1060.convex_measure_prop_of_zmod_lem_200 θ (e := fun _ => tendstoDef sc 3) (fun _ => h_eq_hyp_1590) fun α Z X' h_eq_hyp_4346 =>
      ConvexMeasureNs1060.convex_measure_prop_of_log_lem_80 h_ne_zero_hyp_2022 hθ hT (h_step_hyp_52468 α) (h_log_hyp_306 α) (hM α).2.2.2.2.2.2.1 (h_eq_hyp_6996 α).1.some
        (h_eq_hyp_6996 α).2.1.some (h_eq_hyp_6996 α).2.2.1.some (h_eq_hyp_6996 α).2.2.2.1.some (h_eq_hyp_6996 α).2.2.2.2.1.some
        (h_eq_hyp_6996 α).2.2.2.2.2.some (h_step_hyp_31494 α) (h_log_le_hyp_482 α) (h_eq_hyp_1604 α).2.1.some (hζ α) (h_step_hyp_7920 α) (h_step_hyp_28466 α) (h_step_hyp_43496 α)
        (h_step_hyp_25536 α) (h_step_hyp_48780 α) (h_step_hyp_51512 α) h_eq_hyp_4346
  simp only [h_eq_hyp_6514, h_step_hyp_19858, h_step_hyp_37184] at h3
  have h4 := convex_measure_prop_lem_472 h2 h3
  let ArtinGaloisNs2104 : ∀ s : σ ⊕ σ, w.ConvexMeasureNs1206 sc (Sum.elim Q₀ Q' s)
      (Sum.elim (fun α m μ => min (p α m μ) θ) (fun α m μ => p α m μ - θ) s) := fun s =>
    match s with
    | .inl α => (h_eq_hyp_7438 α).2.1.some
    | .inr α => (h_eq_hyp_8234 α).2.2.1.some
  have h5 := ConvexMeasureNs1060.convex_measure_prop_of_zmod_lem_68 (Q := Sum.elim Q₀ Q') (fun s => (ArtinGaloisNs2104 s).toArtinGaloisNs814.toConvexMeasureNs1988)
    (card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (ideal_exists_lem 2 Prod.fst Prod.snd (IsZmodZmodPropPred26 θ q' y)))) h4
  have hsum : √(∑ _α : σ, tendstoDef sc 3 ^ 2) = tendstoDef sc 3 * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h_eq_hyp_1590, mul_comm]
  have hcard : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  set h_step_hyp_10730 : ℝ := (δ + (tendstoDef sc 1 + 2 * tendstoDef sc 3)) / √2 with h_step_hyp_43620
  have hB : δ * √(Fintype.card σ) + tendstoDef sc 1 * √(Fintype.card σ) + 2 * √(∑ _α : σ, tendstoDef sc 3 ^ 2) =
      h_step_hyp_10730 * √(Fintype.card (σ ⊕ σ)) := by
    rw [hsum, hcard, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), h_step_hyp_43620]
    have : √2 ≠ 0 := by positivity
    field_simp
    ring
  have core_arithmetic_eq_lem_23628 := polynomial_rings_prop_lem_1776 h5 (le_of_eq hB)
  have hσ2 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have h_log_hyp_22 : ∀ s, Real.log ((Sum.elim Q₀ Q' s : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun s => by
    cases s with
    | inl α => exact h_log_hyp α
    | inr α => exact h_det_hyp_44 α
  have h_step_hyp_23694 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 4 ≤ MatrixLinearNs972 s := fun s =>
    (mul_le_mul_of_nonneg_left h_le_hyp_13204 (Nat.cast_nonneg _)).trans (h_step_hyp_45786 s)
  have h_step_hyp_24704 : ∀ s, (MatrixLinearNs972 s : ℝ) * sc.T ^ 4 ≤ ((Sum.elim Q₀ Q' s : ℕ) : ℝ) := fun s => by
    cases s with
    | inl α => exact (hM α).2.2.2.2.2.2.2.1
    | inr α => exact (hM α).2.2.2.2.2.2.2.2
  have h7 := ConvexMeasureNs2234.convex_measure_eq_of_log_card_lem_14 hT hσ2 _ h_log_hyp_22 ArtinGaloisNs2104 core_arithmetic_eq_lem_23628 h_step_hyp_23694 h_step_hyp_24704 J
  refine ⟨h7.1, fun A X h_log_hyp_334 => ?_⟩
  have d := h7.2 A X h_log_hyp_334
  have d0 := dist_nonneg.trans d
  rcases (Real.sqrt_nonneg (Fintype.card (σ ⊕ σ) : ℝ)).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero] at d ⊢
    exact d
  · have hnn : 0 ≤ h_step_hyp_10730 + 2 * tendstoDef sc 1 := (mul_nonneg_iff_of_pos_right hpos).mp d0
    exact d.trans (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_1234 hT hnn) hpos.le)

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1932
