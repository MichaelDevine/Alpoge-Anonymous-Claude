module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ZmodZmod4
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureLogPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ZmodEqLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureLogPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs866ArtinGaloisEq
import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs562

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem zmod_eq_lem_1066 (q q' : ℕ) [NeZero q] [NeZero q'] :
    CoreArithmeticNs118 (fun p : ZMod q × ZMod q' => p.1 + ((p.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {p : ZMod q × ZMod q' // p.1 + ((p.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem convex_measure_le_lem_1828 {sc : CoreArithmeticNs3364} (hT : IsTendstoEqPred20 sc) {dA d D' : ℝ} (h_sum_le_hyp_20 : dA ≤ 2 * tendstoDef sc 2) (core_arithmetic_exists_lem_828 : 0 ≤ d)
    (h_step_hyp_608 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2 +
      4 * tendstoDef sc 2 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2) + 4 * tendstoDef sc 2 ^ 2) :
    dA + d ≤ tendstoDef sc 3 := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_2864
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  set u : ℝ := sc.T ^ (1 / 5400 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow val_fld_5822 (by norm_num)
  have hu0 : 0 < u := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 5400) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]
    congr 1
    ring
  have hε : tendstoDef sc 2 = (u ^ 600)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold tendstoDef
    norm_num
  have h_le_hyp_3184 : tendstoDef sc 3 = (u ^ 200)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold tendstoDef
    norm_num
  have h_le_hyp_11280 : sc.T ^ (1 / 100 : ℝ) = u ^ 54 := by
    rw [← deriv_coeff_nat_deg_le_lem_6]
    norm_num
  have h_step_hyp_98 : sc.T = u ^ 5400 := by
    rw [← deriv_coeff_nat_deg_le_lem_6]
    norm_num
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ u ^ 73 := by
    by_contra hlt
    push_neg at hlt
    have h1 : (u ^ 73) ^ 74 ≤ 6 ^ 74 := pow_le_pow_left₀ (by positivity) hlt.le 74
    have h2 : u ^ 5400 ≤ (u ^ 73) ^ 74 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have h3 : (6 : ℝ) ^ 74 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_step_hyp_26376 : sc.T < sc.T :=
      calc sc.T = u ^ 5400 := h_step_hyp_98
        _ ≤ (u ^ 73) ^ 74 := h2
        _ ≤ 6 ^ 74 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := val_fld_2864
    exact lt_irrefl _ h_step_hyp_26376
  have h_step_hyp_12090 : 6 * (u ^ 273)⁻¹ ≤ tendstoDef sc 3 := by
    rw [h_le_hyp_3184, show u ^ 273 = u ^ 200 * u ^ 73 by ring, mul_inv]
    have ha : 0 < (u ^ 200)⁻¹ := by positivity
    have hb : u ^ 73 * (u ^ 73)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have polynomial_rings_eq_lem_496 : 0 < (u ^ 73)⁻¹ := by positivity
    have h_step_hyp_37586 : 6 * (u ^ 73)⁻¹ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 polynomial_rings_eq_lem_496.le]
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_37586 ha.le]
  set ε := tendstoDef sc 2 with h_step_hyp_16728
  set k : ℝ := (u ^ 273)⁻¹ with hk
  have core_arithmetic_exists_lem_758 : 0 < k := by positivity
  have schemes_curves_mem_lem_272 : k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have h_le_hyp_15150 : 1 ≤ u ^ 54 := one_le_pow₀ hu1
  have hs : sc.T ^ (1 / 100 : ℝ) * ε = k ^ 2 := by
    rw [h_le_hyp_11280, hε, hk]
    field_simp
  have h_step_hyp_62856 : ε * u ^ 54 = k ^ 2 := by rw [← hs, h_le_hyp_11280, mul_comm]
  have h_step_hyp_60538 : ε ≤ k ^ 2 := by
    rw [← h_step_hyp_62856]
    exact le_mul_of_one_le_right hε0 h_le_hyp_15150
  have core_arithmetic_eq_lem_1694 : k ^ 2 ≤ 1 := by nlinarith
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 2 * u ^ 54 := by
    have val_fld_5152 : D' ^ 2 ≤ (u ^ 54) ^ 2 := pow_le_pow_left₀ h_step_hyp_608 (by rwa [h_le_hyp_11280] at hD') 2
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ √((2 * u ^ 54) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [hs]
          nlinarith [mul_le_mul h_le_hyp_15150 h_le_hyp_15150 zero_le_one (by linarith)]
      _ = 2 * u ^ 54 := Real.sqrt_sq (by positivity)
  have h4 : 4 * ε * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ε) ≤ 8 * k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * ε)
    nlinarith [this, h_step_hyp_62856]
  have hε2 : ε ^ 2 ≤ k ^ 2 := by nlinarith
  have h_le_hyp_9710 : d ^ 2 ≤ (4 * k) ^ 2 := by
    have e1 : (4 * k) ^ 2 = 16 * k ^ 2 := by ring
    rw [e1]
    linarith [hd, h4, hε2, hs]
  have h_eq_hyp_7690 : d ≤ 4 * k := (pow_le_pow_iff_left₀ core_arithmetic_exists_lem_828 (by positivity) two_ne_zero).mp h_le_hyp_9710
  have h_le_hyp_916 : k ^ 2 ≤ k := by nlinarith
  linarith

theorem convex_measure_prop_of_log_lem_62 {sc : CoreArithmeticNs3364} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (hθ : sc.T⁻¹ ≤ θ) (h_le_hyp_10488 : θ ≤ 1) (hT : IsTendstoEqPred20 sc)
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_log_le_hyp_482 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc Q a) (MatrixLinearNs1444 : w.ConvexMeasureNs1206 sc Q fun m μ => min (a m μ) θ)
    (h_step_hyp_16160 : w.ConvexMeasureNs1206 sc Q fun m μ => a m μ - θ) (h_step_hyp_51454 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • a))
    (h_step_hyp_4292 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)))
    (h_step_hyp_50220 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ)))
    (h_step_hyp_42328 : w.ConvexMeasureNs1206 sc Q₂ fun m μ => min (a m μ) θ)
    {ζ : ZmodLogZmodStruct w sc q a} {h_step_hyp_55514 : ZmodLogZmodStruct w sc q fun m μ => min (a m μ) θ}
    {h_step_hyp_50368 : ZmodLogZmodStruct w sc q' fun m μ => a m μ - θ} {h_step_hyp_38028 : ZmodLogZmodStruct w sc q fun m μ => a m μ - θ}
    {h_step_hyp_44986 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • a)}
    {h_step_hyp_16724 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))}
    {h_step_hyp_49226 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => a m μ - θ))}
    (hζ : AbsZmodStruct2 ζ) (h_step_hyp_7920 : AbsZmodStruct2 h_step_hyp_55514) (h_step_hyp_28466 : AbsZmodStruct2 h_step_hyp_50368) (h_step_hyp_43496 : AbsZmodStruct2 h_step_hyp_38028) (h_step_hyp_25536 : AbsZmodStruct2 h_step_hyp_44986)
    (h_step_hyp_48780 : AbsZmodStruct2 h_step_hyp_16724) (h_step_hyp_51512 : AbsZmodStruct2 h_step_hyp_49226) {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'}
    (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (absDef_484 Z (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2
        (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂
          (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X'))) (h_step_hyp_55514.Y Z) ≤
      tendstoDef sc 3 := by
  have hU : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V →
      MatrixLinearNs1134 fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) :=
    convex_measure_eq_lem_5558 (zmod_eq_lem_1066 q q')
  have hF : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V → MatrixLinearNs1134 fun o => (V o).1 :=
    convex_measure_eq_lem_5558 matrix_linear_eq_lem_9628
  have hS : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V → MatrixLinearNs1134 fun o => (V o).2 :=
    convex_measure_eq_lem_5558 matrix_linear_eq_lem_9380
  let sh : ZMod q × ZMod q' → ZMod q := fun p => p.1 + ((p.2.val : ℕ) : ZMod q)
  let y₀ : ConvexMeasureNs1988 w (ZMod q × ZMod q') := convex_measure_prop_lem_130 θ Prod.snd (ζ.toConvexMeasureNs1988.tensorLiouvilleDef_10 sh hU)
  let y₁ : ConvexMeasureNs1988 w (ZMod q × ZMod q') := convex_measure_prop_lem_130 θ Prod.snd (h_step_hyp_55514.toConvexMeasureNs1988.tensorLiouvilleDef_10 sh hU)
  let y₂ : ConvexMeasureNs1988 w (ZMod q × ZMod q') := h_step_hyp_38028.toConvexMeasureNs1988.tensorLiouvilleDef_10 sh hU
  let h_step_hyp_13088 : ConvexMeasureNs1988 w (ZMod q × ZMod q') := convex_measure_prop_lem_130 θ Prod.snd (h_step_hyp_55514.toConvexMeasureNs1988.tensorLiouvilleDef_10 Prod.fst hF)
  let y₂' : ConvexMeasureNs1988 w (ZMod q × ZMod q') := h_step_hyp_50368.toConvexMeasureNs1988.tensorLiouvilleDef_10 Prod.snd hS
  have hsum : MatrixLinearExpansionNs y₀ (add y₁ y₂) (2 * tendstoDef sc 2) := fun W hW =>
    ConvexMeasureNs1226.convex_measure_prop_of_log_lem_2 (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ h_step_hyp_55370 hq CoreArithmeticNs896 MatrixLinearNs1444 h_step_hyp_16160 h_step_hyp_51454
      h_step_hyp_4292 h_step_hyp_50220 hζ h_step_hyp_7920 h_step_hyp_43496 h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512 hW
  have hg₁ : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd y₁) h_step_hyp_13088 (tendstoDef sc 2) := fun W hW =>
    ConvexMeasureNs1226.convex_measure_prop_of_log_zmod_lem_6 (Z := fun o => (W o).1) (X' := fun o => (W o).2) h_le_hyp_10488 hT hQ h_step_hyp_55370 hq MatrixLinearNs1444 hQ₂
      h_log_le_hyp_482 h_step_hyp_42328 h_step_hyp_7920 hW
  have hg₂ : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd y₂) y₂' (tendstoDef sc 2) := fun W hW =>
    ConvexMeasureNs1226.zmod_eq_of_log_lem_4 (Z := fun o => (W o).1) (X' := fun o => (W o).2) hT hQ h_step_hyp_55370 hq h_step_hyp_16160 h_step_hyp_43496 h_step_hyp_28466 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (h_step_hyp_13088.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2 :=
    ConvexMeasureNs1226.convex_measure_prop_of_log_lem_20 hθ h_le_hyp_10488 hT hQ h_step_hyp_55370 hq CoreArithmeticNs896 MatrixLinearNs1444 h_step_hyp_16160 h_step_hyp_51454 hQ₂ h_log_le_hyp_482 h_step_hyp_42328 h_step_hyp_7920 h_step_hyp_43496 h_step_hyp_28466 h_step_hyp_25536 h_eq_hyp_4346
  have log_height_finrank_log_le_lem_8 : dist (h_step_hyp_13088.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    ConvexMeasureNs1226.convex_measure_prop_of_log_zmod_lem_20 h_le_hyp_10488 hT hQ h_step_hyp_55370 hq MatrixLinearNs1444 h_step_hyp_16160 h_step_hyp_7920 h_step_hyp_28466 h_eq_hyp_4346
  have h_eq_hyp_5220 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have h_step_hyp_51018 : 0 ≤ tendstoDef sc 2 := Real.rpow_nonneg h_eq_hyp_5220 _
  have hs0 : 0 ≤ sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2 := mul_nonneg (Real.rpow_nonneg h_eq_hyp_5220 _) h_step_hyp_51018
  have hmid := ConvexMeasureNs866.convex_measure_le_lem_4348 h_step_hyp_51018 hs0 hg₁ hg₂ h_eq_hyp_4346 hd
  have hA := MatrixLinearExpansionNs.ideal_exists_lem 2 Prod.fst Prod.snd hsum _ h_eq_hyp_4346
  have h_step_hyp_31246 : absDef_484 Z ((add h_step_hyp_13088 y₂').Y fun o => (Z o, X' o)) = h_step_hyp_55514.Y Z :=
    ConvexMeasureNs1226.convex_measure_eq_of_zmod_lem_218 (θ := θ) h_step_hyp_55514 h_step_hyp_50368 h_eq_hyp_4346
  have hnum := convex_measure_le_lem_1828 hT hA dist_nonneg dist_nonneg log_height_finrank_log_le_lem_8 hmid
  have hlip := ConvexMeasureNs506.convex_measure_le_lem_992 Z ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o))
    ((add h_step_hyp_13088 y₂').Y fun o => (Z o, X' o))
  rw [h_step_hyp_31246] at hlip
  exact hlip.trans ((dist_triangle _ _ _).trans hnum)

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs562

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem card_le_lem_582 : ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → IsTendstoEqPred20 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (a α)) (h_step_hyp_55514 : ∀ α, ZmodLogZmodStruct w sc (q α) fun m μ => min (a α m μ) θ)
      (h_step_hyp_50368 : ∀ α, ZmodLogZmodStruct w sc (q' α) fun m μ => a α m μ - θ)
      (h_step_hyp_38028 : ∀ α, ZmodLogZmodStruct w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, AbsZmodStruct2 (ζ α)) → (∀ α, AbsZmodStruct2 (h_step_hyp_55514 α)) → (∀ α, AbsZmodStruct2 (h_step_hyp_50368 α)) → (∀ α, AbsZmodStruct2 (h_step_hyp_38028 α)) →
    ∀ (h_step_hyp_44986 : ∀ α, ZmodLogZmodStruct w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (h_step_hyp_16724 : ∀ α, ZmodLogZmodStruct w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (h_step_hyp_49226 : ∀ α, ZmodLogZmodStruct w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, AbsZmodStruct2 (h_step_hyp_44986 α)) → (∀ α, AbsZmodStruct2 (h_step_hyp_16724 α)) → (∀ α, AbsZmodStruct2 (h_step_hyp_49226 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) (a α)) ∧ Nonempty (w.ConvexMeasureNs1206 sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.ConvexMeasureNs1206 sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.ConvexMeasureNs1206 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.ConvexMeasureNs1206 sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    MatrixLinearExpansionNs (IsZmodZmodPropPred38 θ q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988)
      (tendstoDef sc 3 * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ hθ h_le_hyp_10488 hT _ ζ h_step_hyp_55514 h_step_hyp_50368 h_step_hyp_38028 hζ h_step_hyp_7920 h_step_hyp_28466 h_step_hyp_43496 h_step_hyp_44986 h_step_hyp_16724 h_step_hyp_49226 h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512
    hq hQ h_step_hyp_55370 matrix_eq_zero_lem_168 h_step_hyp_25520 Q₂ _ hQ₂ h_log_le_hyp_482 h_step_hyp_43068
  have h_le_hyp_3768 : 0 ≤ tendstoDef sc 3 := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have h_eq_hyp_1326 : MatrixLinearExpansionNs (IsZmodZmodPropPred38 θ q' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_55514 α).toConvexMeasureNs1988)
      (√(∑ _α : σ, tendstoDef sc 3 ^ 2)) := by
    refine ConvexMeasureNs1226.convex_measure_prop_of_zmod_lem_266 θ (e := fun _ => tendstoDef sc 3) (fun _ => h_le_hyp_3768) (fun α Z X' h_eq_hyp_4346 => ?_)
    obtain ⟨CoreArithmeticNs896, MatrixLinearNs1444, h_step_hyp_16160⟩ := matrix_eq_zero_lem_168 α
    obtain ⟨h_step_hyp_51454, h_step_hyp_4292, h_step_hyp_50220⟩ := h_step_hyp_25520 α
    exact ConvexMeasureNs562.convex_measure_prop_of_log_lem_62 hθ h_le_hyp_10488 hT (hq α) (hQ α) (h_step_hyp_55370 α) (hQ₂ α) (h_log_le_hyp_482 α) CoreArithmeticNs896.some MatrixLinearNs1444.some h_step_hyp_16160.some
      h_step_hyp_51454.some h_step_hyp_4292.some h_step_hyp_50220.some (h_step_hyp_43068 α).some (hζ α) (h_step_hyp_7920 α) (h_step_hyp_28466 α) (h_step_hyp_43496 α) (h_step_hyp_25536 α) (h_step_hyp_48780 α)
      (h_step_hyp_51512 α) h_eq_hyp_4346
  intro X hX
  refine (h_eq_hyp_1326 X hX).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq h_le_hyp_3768]
  ring

end ArtinDedekindLSeries.ConvexMeasureNs1482
