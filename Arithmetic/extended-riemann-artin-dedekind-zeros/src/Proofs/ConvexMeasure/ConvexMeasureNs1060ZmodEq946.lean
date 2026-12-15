module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureLogPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ZmodEqLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1226ConvexMeasureLogPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs866ArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1060

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs1482

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem zmod_eq_lem_946 (n m : ℕ) [NeZero n] [NeZero m] :
    CoreArithmeticNs118 fun v : ZMod n × ZMod m => v.1 + ((v.2.val : ℕ) : ZMod n) := by
  intro c
  have e : {v : ZMod n × ZMod m // v.1 + ((v.2.val : ℕ) : ZMod n) = c} ≃ ZMod m :=
    { toFun := fun v => v.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, rfl⟩
        apply Subtype.ext
        simp
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem convex_measure_eq_lem_4520 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (θ : ℝ≥0) (ξ : ConvexMeasureNs1988 w Γ) (y : ConvexMeasureNs1988 w Δ)
    {V : towerBound → Γ × Δ} (hV : MatrixLinearNs1134 V) :
    core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (ξ.Y (fun o => (V o).1) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) ⊞₂
            y.Y (fun o => (V o).2) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).1)) =
      ξ.Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) := by
  set A : towerBound → Γ := fun o => (V o).1
  set X : towerBound → Δ := fun o => (V o).2
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X) := hV
  obtain ⟨hA, hX, hi⟩ := convex_measure_iff_lem_102.1 h
  have matrix_linear_le_lem_238 : ∀ (ξ₁ : ConvexMeasureNs1988 w Γ) (y₁ p₁ : ConvexMeasureNs1988 w Δ),
      ξ₁.Y A ⊞₂ (y₁.Y X ⊞₂ p₁.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ p₁.Y X := fun ξ₁ y₁ p₁ =>
    (convex_measure_eq_lem_3186 (W := w.A.toConvexMeasureNs210) hi (convex_measure_eq_lem_3976 (ξ₁.mean A hA)) (ξ₁.fix A hA) (y₁.fix X hX)
      (p₁.fix X hX)).2
  have matrix_linear_le_lem_1950 : ∀ (ξ₁ ξ₂ : ConvexMeasureNs1988 w Γ) (y₁ y₂ : ConvexMeasureNs1988 w Δ),
      (ξ₁.Y A ⊞₂ ξ₂.Y A) ⊞₂ (y₁.Y X ⊞₂ y₂.Y X) = (ξ₁.Y A ⊞₂ y₁.Y X) ⊞₂ (ξ₂.Y A ⊞₂ y₂.Y X) := by
    intro ξ₁ ξ₂ y₁ y₂
    have hm : (ξ₁.Y A ⊞₂ ξ₂.Y A).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, ξ₁.mean A hA, ξ₂.mean A hA, add_zero]
    exact ((convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) hi (convex_measure_eq_lem_3976 (ξ₁.mean A hA)) (convex_measure_eq_lem_3976 (ξ₂.mean A hA))
      (convex_measure_eq_lem_3976 hm) (ξ₁.fix A hA) (ξ₂.fix A hA) (y₁.fix X hX) (y₂.fix X hX)).2.2).symm
  have hs := convex_measure_eq_of_inj_lem_46 θ (φ := Prod.fst) (ψ := Prod.snd) (fun a b hab => by simpa using hab)
    (ConvexMeasureNs1988.box ξ y) V hV hi (ξ.fix A hA) (y.fix X hX) (ξ.mean A hA) (y.mean X hX) rfl
  have hz : ∀ (Γ' : Type) [Fintype Γ'] (U : towerBound → Γ'), (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ').Y U = 0 := fun _ _ _ => rfl
  have e1 : ξ.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ y.Y X ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A =
      (ξ.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ y.Y X) := by
    have a1 := matrix_linear_le_lem_238 ξ (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y
    have a2 := matrix_linear_le_lem_1950 ξ (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) (add (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y) mvpoly_poly_eq_lem_20
    simp only [hz, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at a2
    change ξ.Y A ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ y.Y X) = (ξ.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ⊞₂ y.Y X at a1
    change (ξ.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ y.Y X) =
      (ξ.Y A ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ y.Y X)) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A at a2
    rw [← a1, a2]
  have e2 : (ξ.Y A ⊞₂ y.Y X ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X =
      (ξ.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) ⊞₂ (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ y.Y X) := by
    have mvpoly_poly_eq_lem_1986 := matrix_linear_le_lem_1950 ξ (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y mvpoly_poly_eq_lem_20
    simp only [hz, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at mvpoly_poly_eq_lem_1986
    change (ξ.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) ⊞₂ y.Y X = (ξ.Y A ⊞₂ y.Y X) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A at mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_4406 := matrix_linear_le_lem_238 (add ξ (ConvexMeasureNs1988.coreArithmeticDef_2316 θ)) y (ConvexMeasureNs1988.coreArithmeticDef_2316 θ)
    change (ξ.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) ⊞₂ (y.Y X ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) =
      ((ξ.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) ⊞₂ y.Y X) ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X at polynomial_rings_eq_lem_4406
    rw [← mvpoly_poly_eq_lem_1986, ← polynomial_rings_eq_lem_4406, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (y.Y X)]
  change core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (ξ.Y A ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ y.Y X ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) = _
  rw [e1, ← e2]
  exact hs

theorem convex_measure_le_lem_3442 (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    2 * tendstoDef sc 2 + √(sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2 +
      4 * tendstoDef sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2) + 4 * tendstoDef sc 2 ^ 2) ≤
      tendstoDef sc 3 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have e2 : tendstoDef sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold tendstoDef; norm_num
  have matrix_linear_eq_lem_9940 : tendstoDef sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold tendstoDef; norm_num
  set r : ℝ := sc.T ^ (-(91 / 1800 : ℝ)) with hr
  set k : ℝ := sc.T ^ (1 / 100 : ℝ) with hk
  set ε : ℝ := tendstoDef sc 2 with hε
  have hr0 : 0 ≤ r := by positivity
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by positivity
  have hε0 : 0 ≤ ε := by rw [e2]; positivity
  have h_step_hyp_21700 : k * ε = r ^ 2 := by
    rw [e2, hk, hr, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le, ← Real.rpow_add val_fld_2864]
    norm_num
  have h_lt_hyp_1670 : ε ≤ r := by
    rw [e2, hr]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hsq : √(k ^ 2 + k * ε) ≤ k + r := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [h_step_hyp_21700]
    nlinarith
  have core_arithmetic_prop_lem_2620 : k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2 ≤ (4 * r) ^ 2 := by
    have h1 : 4 * ε * √(k ^ 2 + k * ε) ≤ 4 * ε * (k + r) := by gcongr
    have h2 : ε * r ≤ r * r := by gcongr
    nlinarith
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 4 * r := by
    rw [Real.sqrt_le_left (by positivity)]
    exact core_arithmetic_prop_lem_2620
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ sc.T ^ (657 / 48600 : ℝ) := by
    have a1 : (6 : ℝ) ^ (100 : ℕ) ≤ sc.T := by
      refine le_trans ?_ hT
      calc (6 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (100 : ℕ) := by gcongr; norm_num
        _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have a2 : (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
    calc (6 : ℝ) = ((6 : ℝ) ^ (100 : ℕ)) ^ ((100 : ℕ) : ℝ)⁻¹ := a2
      _ ≤ sc.T ^ ((100 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) a1 (by positivity)
      _ ≤ sc.T ^ (657 / 48600 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h3 : 6 * r ≤ tendstoDef sc 3 := by
    have : tendstoDef sc 3 = r * sc.T ^ (657 / 48600 : ℝ) := by
      rw [matrix_linear_eq_lem_9940, hr, ← Real.rpow_add val_fld_2864]; norm_num
    rw [this]
    nlinarith
  calc 2 * ε + √(k * ε + 4 * ε * √(k ^ 2 + k * ε) + 4 * ε ^ 2) ≤ 2 * r + 4 * r := by gcongr
    _ = 6 * r := by ring
    _ ≤ tendstoDef sc 3 := h3

theorem convex_measure_prop_of_log_lem_80 {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂] {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ : sc.T⁻¹ ≤ θ) (h_le_hyp_10488 : θ ≤ 1) (hT : IsTendstoEqPred20 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (CoreArithmeticNs896 : w.ConvexMeasureNs1206 sc Q a) (MatrixLinearNs1444 : w.ConvexMeasureNs1206 sc Q (fun m μ => min (a m μ) θ)) (h_step_hyp_16160 : w.ConvexMeasureNs1206 sc Q (fun m μ => a m μ - θ))
    (h_step_hyp_51454 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • a)) (h_step_hyp_4292 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ))))
    (h_step_hyp_50220 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ))))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_log_le_hyp_482 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_hyp_42328 : w.ConvexMeasureNs1206 sc Q₂ (fun m μ => min (a m μ) θ))
    {ζ : ZmodLogZmodStruct w sc q a} {h_step_hyp_55514 : ZmodLogZmodStruct w sc q (fun m μ => min (a m μ) θ)}
    {h_step_hyp_50368 : ZmodLogZmodStruct w sc q' (fun m μ => a m μ - θ)} {h_step_hyp_38028 : ZmodLogZmodStruct w sc q (fun m μ => a m μ - θ)}
    {h_step_hyp_44986 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • a)} {h_step_hyp_16724 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => min (a m μ) θ)))}
    {h_step_hyp_49226 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + (fun m μ => a m μ - θ)))}
    (hζ : AbsZmodStruct2 ζ) (h_step_hyp_7920 : AbsZmodStruct2 h_step_hyp_55514) (h_step_hyp_28466 : AbsZmodStruct2 h_step_hyp_50368) (h_step_hyp_43496 : AbsZmodStruct2 h_step_hyp_38028) (h_step_hyp_25536 : AbsZmodStruct2 h_step_hyp_44986) (h_step_hyp_48780 : AbsZmodStruct2 h_step_hyp_16724)
    (h_step_hyp_51512 : AbsZmodStruct2 h_step_hyp_49226) {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ⊞₂
        θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z))
      (h_step_hyp_55514.Y Z ⊞₂ h_step_hyp_50368.Y X') ≤ tendstoDef sc 3 := by
  have hm := zmod_eq_lem_946 q q'
  let y₀ : ConvexMeasureNs1988 w (ZMod q × ZMod q') :=
    convex_measure_prop_lem_130 θ Prod.snd (tensorLiouvilleDef_10 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm ζ.toConvexMeasureNs1988)
  let y₁ : ConvexMeasureNs1988 w (ZMod q × ZMod q') :=
    convex_measure_prop_lem_130 θ Prod.snd (tensorLiouvilleDef_10 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm h_step_hyp_55514.toConvexMeasureNs1988)
  let y₂ : ConvexMeasureNs1988 w (ZMod q × ZMod q') :=
    tensorLiouvilleDef_10 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hm h_step_hyp_38028.toConvexMeasureNs1988
  let h_step_hyp_13088 : ConvexMeasureNs1988 w (ZMod q × ZMod q') := convex_measure_prop_lem_130 θ Prod.snd (tensorLiouvilleDef_10 Prod.fst matrix_linear_eq_lem_9628 h_step_hyp_55514.toConvexMeasureNs1988)
  let y₂' : ConvexMeasureNs1988 w (ZMod q × ZMod q') := tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380 h_step_hyp_50368.toConvexMeasureNs1988
  have hA : MatrixLinearExpansionNs y₀ (add y₁ y₂) (2 * tendstoDef sc 2) := fun V hV =>
    ConvexMeasureNs1226.convex_measure_prop_of_log_lem_2 hT hQ h_step_hyp_55370 hq CoreArithmeticNs896 MatrixLinearNs1444 h_step_hyp_16160 h_step_hyp_51454 h_step_hyp_4292 h_step_hyp_50220 hζ h_step_hyp_7920 h_step_hyp_43496 h_step_hyp_25536 h_step_hyp_48780 h_step_hyp_51512
      (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₁ : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd y₁) h_step_hyp_13088 (tendstoDef sc 2) := fun V hV =>
    ConvexMeasureNs1226.convex_measure_prop_of_log_zmod_lem_6 h_le_hyp_10488 hT hQ h_step_hyp_55370 hq MatrixLinearNs1444 hQ₂ h_log_le_hyp_482 h_step_hyp_42328 h_step_hyp_7920 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have h₂ : MatrixLinearExpansionNs (ideal_exists_lem 1 Prod.fst Prod.snd y₂) y₂' (tendstoDef sc 2) := fun V hV =>
    ConvexMeasureNs1226.zmod_eq_of_log_lem_4 hT hQ h_step_hyp_55370 hq h_step_hyp_16160 h_step_hyp_43496 h_step_hyp_28466 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
  have val_fld_2864 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hε : 0 ≤ tendstoDef sc 2 := Real.rpow_nonneg val_fld_2864 _
  have core_arithmetic_exists_lem_758 : 0 ≤ sc.T ^ (1 / 100 : ℝ) := Real.rpow_nonneg val_fld_2864 _
  set E : ℝ := 2 * tendstoDef sc 2 + √(sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2 +
      4 * tendstoDef sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2) + 4 * tendstoDef sc 2 ^ 2) with hE
  have hC : MatrixLinearExpansionNs (ideal_exists_lem 2 Prod.fst Prod.snd y₀) (add h_step_hyp_13088 y₂') E := by
    intro V hV
    have hd : dist (y₁.Y V) (y₂.Y V) ^ 2 ≤ dist (h_step_hyp_13088.Y V) (y₂'.Y V) ^ 2 + sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2 :=
      ConvexMeasureNs1226.convex_measure_prop_of_log_lem_20 hθ h_le_hyp_10488 hT hQ h_step_hyp_55370 hq CoreArithmeticNs896 MatrixLinearNs1444 h_step_hyp_16160 h_step_hyp_51454 hQ₂ h_log_le_hyp_482 h_step_hyp_42328 h_step_hyp_7920 h_step_hyp_43496 h_step_hyp_28466 h_step_hyp_25536
        (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have hmid := ConvexMeasureNs866.convex_measure_le_lem_4348 hε (mul_nonneg core_arithmetic_exists_lem_758 hε) h₁ h₂ hV hd
    have hdl : dist (h_step_hyp_13088.Y V) (y₂'.Y V) ≤ sc.T ^ (1 / 100 : ℝ) :=
      ConvexMeasureNs1226.convex_measure_prop_of_log_zmod_lem_20 h_le_hyp_10488 hT hQ h_step_hyp_55370 hq MatrixLinearNs1444 h_step_hyp_16160 h_step_hyp_7920 h_step_hyp_28466 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV
    have h_le_hyp_13588 : dist (h_step_hyp_13088.Y V) (y₂'.Y V) ^ 2 ≤ (sc.T ^ (1 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hdl 2
    have hB := MatrixLinearExpansionNs.ideal_exists_lem 2 Prod.fst Prod.snd hA V hV
    have hsq : dist ((ideal_exists_lem 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add h_step_hyp_13088 y₂').Y V) ^ 2 ≤
        sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2 +
          4 * tendstoDef sc 2 * √((sc.T ^ (1 / 100 : ℝ)) ^ 2 + sc.T ^ (1 / 100 : ℝ) * tendstoDef sc 2) + 4 * tendstoDef sc 2 ^ 2 := by
      refine hmid.trans ?_
      gcongr
    calc dist ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y V) ((add h_step_hyp_13088 y₂').Y V)
        ≤ dist ((ideal_exists_lem 2 Prod.fst Prod.snd y₀).Y V) ((ideal_exists_lem 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) +
          dist ((ideal_exists_lem 2 Prod.fst Prod.snd (add y₁ y₂)).Y V) ((add h_step_hyp_13088 y₂').Y V) := dist_triangle _ _ _
      _ ≤ E := add_le_add hB ((le_abs_self _).trans (Real.abs_le_sqrt hsq))
  have hF := MatrixLinearExpansionNs.card_prop_lem_8 θ (MatrixLinearExpansionNs.convex_measure_prop_lem_130 θ Prod.fst hC) (fun o => (Z o, X' o)) h_eq_hyp_4346
  have key : dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂
        θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ⊞₂
        θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z))
      ((card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (add h_step_hyp_13088 y₂'))).Y (fun o => (Z o, X' o))) ≤ E := hF
  have hreg : (card_prop_lem_8 θ (convex_measure_prop_lem_130 θ Prod.fst (add h_step_hyp_13088 y₂'))).Y (fun o => (Z o, X' o)) = h_step_hyp_55514.Y Z ⊞₂ h_step_hyp_50368.Y X' :=
    convex_measure_eq_lem_4520 θ h_step_hyp_55514.toConvexMeasureNs1988 h_step_hyp_50368.toConvexMeasureNs1988 h_eq_hyp_4346
  rw [hreg] at key
  exact key.trans (convex_measure_le_lem_3442 hT.1)

end ArtinDedekindLSeries.ConvexMeasureNs1060
