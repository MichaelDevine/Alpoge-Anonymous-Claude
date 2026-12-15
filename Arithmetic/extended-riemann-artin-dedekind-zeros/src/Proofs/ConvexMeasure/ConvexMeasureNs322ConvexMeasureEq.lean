module

public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs916ConvexMeasurePrime
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs398ZmodLe122
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs120ConvexMeasure544
public import Proofs.CoreArithmetic.ConvexMeasureNs2226CoreArithmeticLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart16
public import Proofs.ConvexMeasure.ConvexMeasureNs838ConvexMeasureExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.ConvexMeasureNs322

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

theorem convex_measure_eq_lem_4664 (h η : ℝ) (r : ℕ) (k₀ : ℤ) :
    IsConvexMeasureLtPred18 h η r k₀ = (ConvexMeasureNs2226.IsCoreArithmeticLePred306 η r k₀).convex_measure_eq_lem_2594 h η := by
  unfold IsConvexMeasureLtPred18
  congr 1
  funext j k
  simp only [ConvexMeasureNs2226.IsCoreArithmeticLePred306, IsSumLePred60]
  by_cases h1 : j < r <;> by_cases h2 : k₀ ≤ k <;> by_cases h3 : k < logDef_50 η <;> simp [h1, h2, h3]

theorem prime_zmod_le_lem (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : ConvexMeasureNs1910 n (IsConvexMeasureLtPred18 h η r k₀) := by
  rw [convex_measure_eq_lem_4664]
  exact AnalyticZeroFree.Cone.ConvexMeasureNs838.convex_measure_exists_lem_366 (AbelianHeightsNs136.measurable_lt_lem_22 (ConvexMeasureNs2226.abs_lt_lem_306 η r k₀) h η) hrn

theorem convex_measure_prop_of_prime_zmod_lem_46 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n m : ℕ} {s : ℕ → ℝ → ℝ≥0}
    (hs : ConvexMeasureNs1910 n s) {E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) :
    CoreArithmeticNs32.primeZmodDef_48 (w := w) P n (fun _ : Unit => fun _ : Fin (m + 1) => s) E (some 0) =
      Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n (fun _ => s) E := by
  unfold CoreArithmeticNs32.primeZmodDef_48
  rw [dif_pos h7]
  have prod_prop_lem : ∀ u : Unit → (w.core P).W'.M.F, core_arithmetic_prop_lem_1546 Finset.univ u = u () := by
    intro u
    unfold core_arithmetic_prop_lem_1546
    rw [Finset.univ_unique, Finset.toList_singleton]
    simp [CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  rw [prod_prop_lem]
  show zmodZmodDef_46 (w.sys P h7) n (fun _ : Fin (m + 1) => s) (fun o l => E o ((), l)) 0 = _
  unfold zmodZmodDef_46
  have h_step_hyp_22448 : (fun ω => sumDef_528 (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (m + 1) => E ω ((), l))) =
      fun ω l => E ω ((), l) := by
    funext ω
    rw [Int.cast_zero]
    unfold sumDef_528
    rw [matrix_ne_lem_16, Matrix.one_mulVec]
  rw [h_step_hyp_22448]
  let e : Fin (m + 1) ≃ Unit × Fin (m + 1) :=
    { toFun := fun l => ((), l), invFun := fun x => x.2, left_inv := fun _ => rfl,
      right_inv := fun x => by cases x; rfl }
  exact AnalyticZeroFree.Cone.core_arithmetic_eq_of_prime_zmod_lem_4 (w.sys P h7) e (a := fun _ => s) (fun _ => hs) hE

theorem core_arithmetic_eq_lem_20836 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    ∃ c : ℝ, 5 / 2 ≤ c ∧ c ^ 10935 = T ∧ ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = c ^ k := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  refine ⟨T ^ (1 / 10935 : ℝ), ?_⟩
  have h_le_hyp_6536 : ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = (T ^ (1 / 10935 : ℝ)) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; congr 1; ring
  have h_card_hyp_30 : (T ^ (1 / 10935 : ℝ)) ^ 10935 = T := by
    rw [← h_le_hyp_6536 10935]; norm_num
  refine ⟨?_, h_card_hyp_30, h_le_hyp_6536⟩
  have h1 : (10 : ℝ) ^ (5000 / 10935 : ℝ) ≤ T ^ (1 / 10935 : ℝ) := by
    calc (10 : ℝ) ^ (5000 / 10935 : ℝ) = ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 10935 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ T ^ (1 / 10935 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (10 : ℝ) ^ (2 / 5 : ℝ) ≤ (10 : ℝ) ^ (5000 / 10935 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : (5 / 2 : ℝ) ≤ (10 : ℝ) ^ (2 / 5 : ℝ) := by
    have h5 : ((10 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt
    push_neg at hlt
    have core_arithmetic_eq_lem_23628 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num : (5 : ℕ) ≠ 0)
    rw [h5] at core_arithmetic_eq_lem_23628
    norm_num at core_arithmetic_eq_lem_23628
  linarith

theorem convex_measure_le_lem_652 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1 / 4 := by
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨c, hc, -, h_le_hyp_6536⟩ := core_arithmetic_eq_lem_20836 hT
  have core_arithmetic_eq_lem_18972 : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le, ← h_le_hyp_6536 15]; norm_num
  rw [core_arithmetic_eq_lem_18972]
  have h_norm_lt_hyp_10 : (44 : ℝ) ≤ c ^ 15 := by
    have := pow_le_pow_left₀ (by norm_num) hc 15
    norm_num at this
    linarith
  have h_lt_hyp_2090 : 0 < c ^ 15 := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h_lt_hyp_2090]
  linarith

theorem core_arithmetic_le_lem_1234 {T K lq e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hK1 : 1 ≤ K) (hK : K ≤ T ^ (1 / 100000 : ℝ))
    (h_log_lt_hyp_62 : 0 ≤ lq) (hlq : lq ≤ T ^ (1 / 1000 : ℝ)) (he : e ≤ T ^ (-20 : ℝ)) :
    (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
        Real.sqrt (K * lq) + 1000 * 1 * e * T * K ≤ T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  obtain ⟨c, hc, h_card_hyp_30, h_le_hyp_6536⟩ := core_arithmetic_eq_lem_20836 hT
  have hc0 : 0 < c := by linarith
  have core_arithmetic_eq_lem_18972 : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le, ← h_le_hyp_6536 15]; norm_num
  have h_eq_hyp_5750 : T ^ (-((1 / 3 : ℝ) ^ 7)) = (c ^ 5)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le, ← h_le_hyp_6536 5]; norm_num
  have e1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ (c ^ 15)⁻¹ := by
    rw [← core_arithmetic_eq_lem_18972]; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hKc : K ≤ c := by
    refine hK.trans ?_
    have h1 := h_le_hyp_6536 1
    rw [pow_one] at h1
    rw [← h1]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_13184 : K * lq ≤ (c ^ 6) ^ 2 := by
    rw [← pow_mul, ← h_le_hyp_6536 12]
    calc K * lq ≤ T ^ (1 / 100000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul hK hlq h_log_lt_hyp_62 (Real.rpow_nonneg val_fld_2864.le _)
      _ = T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add val_fld_2864 _ _).symm
      _ ≤ T ^ (((6 * 2 : ℕ) : ℝ) / 10935) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hs : Real.sqrt (K * lq) ≤ c ^ 6 :=
    (Real.sqrt_le_sqrt h_le_hyp_13184).trans_eq (Real.sqrt_sq (by positivity))
  have hsK : Real.sqrt K ≤ c := Real.sqrt_le_iff.mpr ⟨hc0.le, by nlinarith⟩
  have h_mem_hyp_1064 : c ^ 20 ≤ T := by
    rw [← h_card_hyp_30]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_hyp_37598 : 0 < c ^ 20 := by positivity
  have h_ideal_eq_hyp_18 : e * T ≤ T⁻¹ := by
    have h1 : T ^ (-20 : ℝ) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h2 : T ^ (-2 : ℝ) = (T ^ 2)⁻¹ := by rw [Real.rpow_neg val_fld_2864.le]; norm_num
    calc e * T ≤ (T ^ 2)⁻¹ * T := mul_le_mul_of_nonneg_right (he.trans (h1.trans h2.le)) val_fld_2864.le
      _ = T⁻¹ := by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ val_fld_2864.ne', mul_one]
  have matrix_linear_le_lem_2088 : 1 * Real.sqrt K / T ≤ (c ^ 15)⁻¹ := by
    rw [one_mul, div_le_iff₀ val_fld_2864]
    calc Real.sqrt K ≤ c := hsK
      _ ≤ c ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (c ^ 15)⁻¹ * c ^ 20 := by field_simp; try ring
      _ ≤ (c ^ 15)⁻¹ * T := mul_le_mul_of_nonneg_left h_mem_hyp_1064 (by positivity)
  have hb1 : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T ≤
      16 * (c ^ 15)⁻¹ := by
    rw [core_arithmetic_eq_lem_18972]; linarith [e1, matrix_linear_le_lem_2088]
  have h_le_hyp_7684 : (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
      Real.sqrt (K * lq) ≤ 16 * (c ^ 15)⁻¹ * c ^ 6 :=
    mul_le_mul hb1 hs (Real.sqrt_nonneg _) (by positivity)
  have h_le_hyp_6342 : 1000 * 1 * e * T * K ≤ 1000 * (c ^ 19)⁻¹ := by
    have hTi : T⁻¹ ≤ (c ^ 20)⁻¹ := inv_anti₀ h_step_hyp_37598 h_mem_hyp_1064
    calc 1000 * 1 * e * T * K = 1000 * (e * T) * K := by ring
      _ ≤ 1000 * (c ^ 20)⁻¹ * c :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h_ideal_eq_hyp_18.trans hTi) (by norm_num)) hKc (by linarith)
            (by positivity)
      _ = 1000 * (c ^ 19)⁻¹ := by field_simp; try ring
  have key : 16 * c ^ 10 + 1000 ≤ c ^ 14 := by
    have h4 : (39 : ℝ) ≤ c ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hc 4
      norm_num at this
      linarith
    have h_step_hyp_48100 : (9000 : ℝ) ≤ c ^ 10 := by
      have := pow_le_pow_left₀ (by norm_num) hc 10
      norm_num at this
      linarith
    have h_le_hyp_2366 : c ^ 14 = c ^ 10 * c ^ 4 := by ring
    nlinarith
  have hfin : 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ ≤ (c ^ 5)⁻¹ := by
    have h_lt_hyp_376 : 0 < c ^ 19 := by positivity
    calc 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ = (16 * c ^ 10 + 1000) / c ^ 19 := by
          field_simp; try ring
      _ ≤ c ^ 14 / c ^ 19 := div_le_div_of_nonneg_right key h_lt_hyp_376.le
      _ = (c ^ 5)⁻¹ := by field_simp; try ring
  rw [h_eq_hyp_5750]
  linarith [h_le_hyp_7684, h_le_hyp_6342, hfin]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.ConvexMeasureNs322

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ConvexMeasureNs322

theorem log_le_lem_762 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q]
    [NeZero artinGaloisDef_686],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 → CoreArithmeticNs3722 β r sc h_step_hyp_43606 US MatrixLinearNs900 Q →
    h_step_hyp_43606 ≤ Real.log Q → sc.T ^ C * artinGaloisDef_686 ≤ Q → zc ≤ Real.log artinGaloisDef_686 →
    ∀ (val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 (convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1))
      (B' : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod Q) (Z : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod artinGaloisDef_686),
      MatrixLinearNs1134 (fun o => (B' o, Z o)) →
      tensorLiouvilleDef_126 ((core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α).Y fun o => IsZmodZmodEqPred20 (B' o) (Z o)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
  obtain ⟨c₁, h₁⟩ := convex_measure_prop_lem_1632
  obtain ⟨c₂, h₂⟩ := convex_measure_eq_lem_4100
  obtain ⟨c₃, h₃⟩ := zmod_le_lem_122
  refine ⟨max c₁ (max c₂ c₃), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q artinGaloisDef_686 _ _ _ h_step_hyp_52294 h_step_hyp_6722 h_step_hyp_59102 h_le_hyp_6522 h_le_hyp_1844 deriv_card_coeff_prop_lem val_fld_1388 α B' Z h_step_hyp_11636
  have hR₁ := ConvexMeasureNs326.mono (le_max_left _ _) h_step_hyp_6722
  have hR₂ := ConvexMeasureNs326.mono ((le_max_left _ _).trans (le_max_right _ _)) h_step_hyp_6722
  have h_le_hyp_12424 := ConvexMeasureNs326.mono ((le_max_right _ _).trans (le_max_right _ _)) h_step_hyp_6722
  have h_step_hyp_17974 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := h_step_hyp_6722.env.polynomial_rings_exists_lem_300
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := h_step_hyp_17974.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_card_hyp_162 : Fintype.card (Unit × Fin (convexMeasureDef_68 β r + 1)) = convexMeasureDef_68 β r + 1 := by simp
  have h_card_hyp_100 : (1 : ℝ) ≤ Fintype.card (Unit × Fin (convexMeasureDef_68 β r + 1)) := by
    rw [h_card_hyp_162]; push_cast; linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ convexMeasureDef_68 β r)]
  have h_card_le_hyp_88 : (Fintype.card (Unit × Fin (convexMeasureDef_68 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) := by
    refine le_trans ?_ h_step_hyp_6722.card_le
    exact_mod_cast Fintype.card_le_of_injective
      (fun b : Unit × Fin (convexMeasureDef_68 β r + 1) => ((α, b.2) : ArtinGaloisNs1314 Φ β r)) fun x y hxy => by
        obtain ⟨⟨⟩, i⟩ := x
        obtain ⟨⟨⟩, j⟩ := y
        simp only [Prod.mk.injEq] at hxy
        rw [hxy.2]
  have hσ : (Fintype.card (Unit × Fin (convexMeasureDef_68 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_card_le_hyp_88.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have hS' := h_step_hyp_59102
  obtain ⟨h_le_hyp_8790, -, h_step_hyp_22418, h_step_hyp_252, h_mem_hyp_746⟩ := hS'
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_le_hyp_8374 : (0 : ℝ) < artinGaloisDef_686 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne artinGaloisDef_686))
  have hK1 : (1 : ℝ) ≤ (4 : ℝ) ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ convexMeasureDef_68 β r)]))
      (one_le_pow₀ val_fld_5822)
  have h_le_hyp_11248 : (Q : ℝ) ≤ MatrixLinearNs900 := le_trans (le_mul_of_one_le_left h_ne_zero_hyp_604.le hK1) h_le_hyp_8790
  have h_log_le_hyp_76 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  have h_log_le_hyp_576 : Real.log Q ≤ Real.log MatrixLinearNs900 := Real.log_le_log h_ne_zero_hyp_604 h_le_hyp_11248
  have h_log_le_hyp_626 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_le_hyp_48 : Real.log Q ≤ US := h_log_le_hyp_576.trans h_step_hyp_22418
  have h_step_hyp_56282 : (artinGaloisDef_686 : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h_le_hyp_1844
    linarith
  have h_le_hyp_14886 : (artinGaloisDef_686 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_le_hyp_8374.le (one_le_pow₀ val_fld_5822)) h_step_hyp_56282
  have h_log_le_hyp_970 : Real.log artinGaloisDef_686 ≤ US := (Real.log_le_log h_le_hyp_8374 h_le_hyp_14886).trans h_log_le_hyp_48
  have hsup := h_step_hyp_6722.abelian_heights_eq_lem_2442 (ConvexMeasureNs2226.IsCoreArithmeticLePred306 η r k₀) (ConvexMeasureNs2226.abs_lt_lem_306 η r k₀)
  rw [← convex_measure_eq_lem_4664] at hsup
  obtain ⟨ConvexMeasureNs1902⟩ := hsup.1 Q h_le_hyp_6522 h_log_le_hyp_48
  obtain ⟨ζ, -⟩ := hsup.2 artinGaloisDef_686 deriv_card_coeff_prop_lem h_log_le_hyp_970
  have hs : ConvexMeasureNs1910 sc.n (IsConvexMeasureLtPred18 h η r k₀) := prime_zmod_le_lem h η k₀ h_step_hyp_6722.r_le
  have h_coeff_eq_hyp_48 := (h₁ h_step_hyp_52294 hR₁ h_step_hyp_59102 val_fld_1388 α).1
  have hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ),
      ∀ E : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
        tensorLiouvilleDef_126 (primeZmodDef_2 h η β r k₀ w sc.n (α.2 : ℕ) P E) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B') ≤
          1 * tensorLiouvilleDef_126 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun _ => IsConvexMeasureLtPred18 h η r k₀) E) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B') +
            4 * ConvexMeasureNs1482.tendstoDef sc 1 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B') := by
    intro P h_step_hyp_36616 h7 E hE
    haveI : (w.core P).W'.IsDense := (w.core P).dense
    obtain ⟨-, h_step_hyp_2280, h_step_hyp_4828, h_step_hyp_43650⟩ := h₂ h_step_hyp_52294 hR₂ P h_step_hyp_36616 (α.2 : ℕ)
    obtain ⟨u₀, h_ne_zero_hyp_810, h_mem_hyp_2220⟩ := h₃ h_step_hyp_52294 h_le_hyp_12424 P h_step_hyp_36616 (α.2 : ℕ)
    have hle : IsConvexMeasureLePred118 (ConvexMeasureNs1482.tendstoDef sc 1) (primeZmodDef_2 h η β r k₀ w sc.n (α.2 : ℕ) P)
        (fun E => Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun _ => IsConvexMeasureLtPred18 h η r k₀) E) := by
      intro E₁ E₂ h12
      have h2 := h_step_hyp_2280 E₁ E₂ h12
      beta_reduce at h2 ⊢
      rwa [convex_measure_prop_of_prime_zmod_lem_46 P h7 hs (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h12)] at h2
    have hV : Loc B' := (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := B') (E' := Z) h_step_hyp_11636).1
    have key := convex_measure_prop_of_zmod_lem_202 (w.sys P h7) hs h_step_hyp_4828 h_step_hyp_43650 hle h_ne_zero_hyp_810
      (fun E hE => (convex_measure_iff_lem_368 _).1 (h_mem_hyp_2220 E hE).1) (fun E hE => (h_mem_hyp_2220 E hE).1) (fun E hE => (h_mem_hyp_2220 E hE).2.1)
      (fun E hE => (h_mem_hyp_2220 E hE).2.2) hE hV
    linarith [key]
  have hε0 : 0 ≤ 11 * ConvexMeasureNs1482.tendstoDef sc 6 := mul_nonneg (by norm_num) (Real.rpow_nonneg val_fld_2864.le _)
  have hε : 11 * ConvexMeasureNs1482.tendstoDef sc 6 ≤ 1 / 4 := convex_measure_le_lem_652 hT
  have prop_fld_1244 : 0 ≤ 4 * ConvexMeasureNs1482.tendstoDef sc 1 := mul_nonneg (by norm_num) (Real.rpow_nonneg val_fld_2864.le _)
  have h_eq_hyp_1326 := ConvexMeasureNs120.convex_measure_prop_of_log_prime_lem_12 h_step_hyp_17974 hσ (fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => ConvexMeasureNs1902) ζ h_step_hyp_56282 h_log_le_hyp_626
    h_mem_hyp_746 h_coeff_eq_hyp_48 hε0 hε zero_le_one prop_fld_1244 h_step_hyp_11636 hP
  refine h_eq_hyp_1326.trans ?_
  unfold ConvexMeasureNs1482.tendstoDef
  exact core_arithmetic_le_lem_1234 hT h_card_hyp_100 h_card_le_hyp_88 h_log_le_hyp_76 h_log_le_hyp_626 h_step_hyp_17974.2.2

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

end
