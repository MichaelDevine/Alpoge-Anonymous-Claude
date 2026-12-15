module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart108
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs562ZmodEq1066
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2118ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1452ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs232CardEq424

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem polynomial_rings_exists_of_inj_lem {T : ℝ} (hT : 1 ≤ T) (Q : σ → ℕ) [∀ α, NeZero (Q α)] (k : ℕ) :
    ∃ Q' : σ → ℕ, (∀ α, NeZero (Q' α)) ∧ (∀ α, (Q α : ℝ) * T ^ k ≤ Q' α) ∧
      ∀ α, Real.log (Q' α) ≤ Real.log (Q α) + k * Real.log T + 1 := by
  have h1 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine ⟨fun α => ⌈(Q α : ℝ) * T ^ k⌉₊, fun α => ⟨?_⟩, fun α =>
    (ArtinDedekindLSeries.ConvexMeasureNs1452.log_le_lem_140 (h1 α) hT k).1, fun α =>
    (ArtinDedekindLSeries.ConvexMeasureNs1452.log_le_lem_140 (h1 α) hT k).2⟩
  have := (ArtinDedekindLSeries.ConvexMeasureNs1452.log_le_lem_140 (h1 α) hT k).1
  have hp : (0 : ℝ) < ⌈(Q α : ℝ) * T ^ k⌉₊ :=
    lt_of_lt_of_le (mul_pos (by linarith [h1 α]) (by positivity)) this
  exact_mod_cast hp.ne'

private theorem convex_measure_le_lem_1288 (hT : IsTendstoEqPred20 sc) : 3 * tendstoDef sc 1 + 2 * tendstoDef sc 3 ≤ tendstoDef sc 4 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  unfold tendstoDef
  have h_step_hyp_31906 : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h5 : (5 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have h_step_hyp_48100 : (5 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ (2 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (5 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
        _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * (2 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h_step_hyp_48100.trans (Real.rpow_le_rpow (by positivity) hT.1 (by norm_num))
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (2 / 81 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := by
    rw [← Real.rpow_add val_fld_2864]
    norm_num
  rw [hsplit]
  have hp : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := Real.rpow_nonneg val_fld_2864.le _
  nlinarith

theorem convex_measure_prop_of_log_card_lem_84 (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {θ : ℝ≥0} (hθ : θ ≤ 1) (h_ne_zero_hyp_2022 : (sc.T)⁻¹ ≤ θ)
    (hp : ∀ α m μ, p α m μ ≤ 1) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (h_mem_hyp_3974 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (p α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc (q' α) (fun m μ => p α m μ - θ), AbsZmodStruct2 ζ)
    (h : ArtinGaloisMemNs2 sc p y lo U δ) :
    ArtinGaloisMemNs2 sc (fun α m μ => min (p α m μ) θ) (IsZmodZmodPropPred38 θ q' y) lo (U - 10 * Real.log sc.T)
      (δ + tendstoDef sc 4) := by
  intro Q _ hQq h_eq_hyp_6570 MatrixLinearNs1444
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_height_hyp_12 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le val_fld_2864]
    have := Real.exp_one_lt_d9
    linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_54196 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpos : ∀ (X : σ → ℕ) [∀ α, NeZero (X α)] (α : σ), (0 : ℝ) < X α := fun X _ α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ (X X' : σ → ℕ) (k : ℕ), (∀ α, (X α : ℝ) * sc.T ^ k ≤ X' α) → ∀ α, (X α : ℝ) ≤ X' α :=
    fun X X' k h α => le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)) (h α)
  obtain ⟨Q₀, h_step_hyp_54322, h_step_hyp_52600, h_log_le_hyp_406⟩ := polynomial_rings_exists_of_inj_lem val_fld_5822 Q 4
  obtain ⟨Q₁, h_step_hyp_16414, h_step_hyp_1996, h_step_hyp_59762⟩ := polynomial_rings_exists_of_inj_lem val_fld_5822 Q₀ 10
  obtain ⟨Q₂, h_step_hyp_28328, h_step_hyp_61028, h_step_hyp_40178⟩ := polynomial_rings_exists_of_inj_lem val_fld_5822 Q₁ 10
  have h_eq_hyp_440 := mvpoly_poly_ideal_exists_lem_42 _ _ _ h_step_hyp_52600
  have h_eq_hyp_4542 := mvpoly_poly_ideal_exists_lem_42 _ _ _ h_step_hyp_1996
  have h_eq_hyp_2412 := mvpoly_poly_ideal_exists_lem_42 _ _ _ h_step_hyp_61028
  have h_le_hyp_7830 : ∀ α, Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => (h_eq_hyp_6570 α).2
  have h_log_hyp_178 : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    push_cast at h_log_le_hyp_406; linarith [h_log_le_hyp_406 α, h_le_hyp_7830 α]
  have h_log_le_hyp_948 : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    push_cast at h_log_le_hyp_406 h_step_hyp_59762 h_step_hyp_40178; linarith [h_log_le_hyp_406 α, h_step_hyp_59762 α, h_step_hyp_40178 α, h_le_hyp_7830 α]
  have h_log_hyp_342 : ∀ α, Real.log (Q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₁ α) (h_eq_hyp_2412 α)).trans (h_log_le_hyp_948 α)
  have h_log_hyp_486 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₀ α) (h_eq_hyp_4542 α)).trans (h_log_hyp_342 α)
  have h_log_le_hyp_946 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_eq_hyp_6570 α).1.trans (Real.log_le_log (hpos Q α) (h_eq_hyp_440 α))
  have h_log_le_hyp_610 : ∀ α, lo ≤ Real.log (Q₁ α) := fun α =>
    (h_log_le_hyp_946 α).trans (Real.log_le_log (hpos Q₀ α) (h_eq_hyp_4542 α))
  have h_log_le_hyp_1082 : ∀ α, lo ≤ Real.log (Q₂ α) := fun α =>
    (h_log_le_hyp_610 α).trans (Real.log_le_log (hpos Q₁ α) (h_eq_hyp_2412 α))
  have h_le_hyp_11202 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (h_eq_hyp_440 α)
  have h_step_hyp_36538 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₁ α := fun α => (h_le_hyp_11202 α).trans (h_eq_hyp_4542 α)
  have h_step_hyp_53934 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => (h_step_hyp_36538 α).trans (h_eq_hyp_2412 α)
  have h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_le_hyp_7830 α]
  have h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_log_hyp_486 α]
  have h_log_le_hyp_458 : ∀ α, Real.log (Q₁ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_log_hyp_342 α]
  have h_log_le_hyp_482 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_log_le_hyp_948 α]
  have IsIdealSumIdealExistsPred2 := hex Q hQq (fun α => ⟨(h_eq_hyp_6570 α).1, by linarith [h_le_hyp_7830 α]⟩)
  have E₀ := hex Q₀ h_le_hyp_11202 (fun α => ⟨h_log_le_hyp_946 α, h_log_hyp_486 α⟩)
  have E₁ := hex Q₁ h_step_hyp_36538 (fun α => ⟨h_log_le_hyp_610 α, h_log_hyp_342 α⟩)
  have E₂ := hex Q₂ h_step_hyp_53934 (fun α => ⟨h_log_le_hyp_1082 α, h_log_le_hyp_948 α⟩)
  let h_step_hyp_37376 : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (p α) := fun α => Classical.choice (E₀ α).1
  let h_step_hyp_41176 : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (fun m μ => min (p α m μ) θ) := fun α => Classical.choice (E₀ α).2.1
  choose ζ hζ using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (h_step_hyp_37376 α)
  choose h_step_hyp_55514 h_step_hyp_7920 using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (h_step_hyp_41176 α)
  choose h_step_hyp_38028 h_step_hyp_43496 using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (Classical.choice (E₀ α).2.2.1)
  choose h_step_hyp_50368 h_step_hyp_28466 using fun α => convex_measure_eq_of_log_lem_16 hT (h_step_hyp_55370 α) (Classical.choice (IsIdealSumIdealExistsPred2 α).2.2.1)
  choose h_step_hyp_44986 h_step_hyp_25536 using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (Classical.choice (E₀ α).2.2.2.1)
  choose h_step_hyp_16724 h_step_hyp_48780 using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (Classical.choice (E₀ α).2.2.2.2.1)
  choose h_step_hyp_49226 h_step_hyp_51512 using fun α => convex_measure_eq_of_log_lem_16 hT (h_log_hyp α) (Classical.choice (E₀ α).2.2.2.2.2)
  have h_step_hyp_47996 := card_le_lem_582 h_ne_zero_hyp_2022 hθ hT hσ ζ h_step_hyp_55514 h_step_hyp_50368 h_step_hyp_38028 (fun α => (hζ α).2) (fun α => (h_step_hyp_7920 α).2)
    (fun α => (h_step_hyp_28466 α).2) (fun α => (h_step_hyp_43496 α).2) h_step_hyp_44986 h_step_hyp_16724 h_step_hyp_49226 (fun α => (h_step_hyp_25536 α).2) (fun α => (h_step_hyp_48780 α).2)
    (fun α => (h_step_hyp_51512 α).2) h_step_hyp_52600 h_step_hyp_1996 h_log_le_hyp_458 (fun α => ⟨(E₁ α).1, (E₁ α).2.1, (E₁ α).2.2.1⟩)
    (fun α => ⟨(E₁ α).2.2.2.1, (E₁ α).2.2.2.2.1, (E₁ α).2.2.2.2.2⟩) Q₂ h_step_hyp_61028 h_log_le_hyp_482 (fun α => (E₂ α).2.1)
  have h_step_hyp_3672 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) = ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_37376 α).toArtinGaloisNs814.toConvexMeasureNs1988 := by
    congr 1; funext α; exact (hζ α).1
  have em : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988) = ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_41176 α).toArtinGaloisNs814.toConvexMeasureNs1988 := by
    congr 1; funext α; exact (h_step_hyp_7920 α).1
  rw [h_step_hyp_3672, em] at h_step_hyp_47996
  have hST : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_hyp α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg val_fld_2864.le _)
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add val_fld_2864]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.T := hσ.trans h_step_hyp_54196
    have val_fld_5644 : sc.T ≤ sc.T ^ 3 := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 3 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
      rw [this]; nlinarith [sc.artin_galois_le_lem_1846]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have h_le_hyp_12938 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    (hq α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)) (hQq α))
  have h_step_hyp_63372 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (Nat.cast_nonneg _)) (hQq α)
  have hJ₀ := h Q₀ h_le_hyp_11202 (fun α => ⟨h_log_le_hyp_946 α, h_log_hyp_178 α⟩) h_step_hyp_37376
  have hle := ArtinDedekindLSeries.ConvexMeasureNs232.convex_measure_prop_of_log_card_lem_30 hT hσ h_log_hyp h_step_hyp_37376 y hST hτ1 hq h_le_hyp_12938 θ hJ₀
  have h_sum_hyp_116 := convex_measure_prop_lem_472 hle h_step_hyp_47996
  have hb := ArtinDedekindLSeries.ConvexMeasureNs2118.sum_le_lem_506 hT (M := (Fintype.card σ : ℝ)) (by positivity) hσ (by positivity) le_rfl
    val_fld_2864.le le_rfl
  have hA : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * coreArithmeticDef_620 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.polynomial_rings_lt_lem_40])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hB : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * coreArithmeticDef_620 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.polynomial_rings_lt_lem_40])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have h₀ : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_41176 α).toArtinGaloisNs814.toConvexMeasureNs1988) (IsZmodZmodPropPred38 θ q' y)
      ((δ + tendstoDef sc 1 + 2 * tendstoDef sc 3) * √(Fintype.card σ)) := polynomial_rings_prop_lem_1776 h_sum_hyp_116 (by nlinarith)
  have hd := ArtinDedekindLSeries.ConvexMeasureNs1482.computable_abs_le_lem hT hσ (IsZmodZmodPropPred38 θ q' y) h_log_hyp h_step_hyp_41176 h₀ h_step_hyp_63372 h_step_hyp_52600 MatrixLinearNs1444
  refine polynomial_rings_prop_lem_1776 hd ?_
  have := convex_measure_le_lem_1288 hT
  have h_step_hyp_40234 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs1482
