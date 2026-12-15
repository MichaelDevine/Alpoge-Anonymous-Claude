module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs120ConvexMeasure544
public import Proofs.MatrixLinear.ConvexMeasureNs2226MatrixDetLt
public import Proofs.CoreArithmetic.ConvexMeasureNs2226CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs146SumExists286
public import Proofs.ConvexMeasure.ConvexMeasureNs1198AbsLe1790
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasureLog
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeAdd
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

private theorem convex_measure_le_lem_2254 {T a b c : ℝ} (hT : 1 ≤ T) (h : a + b ≤ c) : T ^ a * T ^ b ≤ T ^ c := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hT h

def IsConvexMeasureExistsPred166 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q q₁ artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero q₁] [NeZero artinGaloisDef_686],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁ →
    sc.T ^ C * artinGaloisDef_686 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log artinGaloisDef_686 → h_step_hyp_43606 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₁ ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
        ∀ (v : Fin 3) (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686),
          MatrixLinearNs1134 (fun o => (B' o, Z o)) →
            tensorLiouvilleDef_126 ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ C * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ)

theorem convex_measure_eq_lem_926 : IsConvexMeasureExistsPred166 := by
  obtain ⟨IsTensorLiouvilleLePred, hK⟩ := ConvexMeasureNs398.convex_measure_prop_of_log_lem_50
  refine ⟨IsTensorLiouvilleLePred, 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q q₁ artinGaloisDef_686 _ _ _ _ hN hR h_le_hyp_8790 h_step_hyp_29902 h_det_ne_zero_hyp_2 h_step_hyp_34450 h_log_le_hyp_1162 h_step_hyp_58926 h_step_hyp_51790
    h_step_hyp_18772 h_le_hyp_12914 h_step_hyp_41506 J h_step_hyp_6950 h_step_hyp_62046 v B' Z h_step_hyp_11636
  classical
  have h_step_hyp_13554 : MatrixLinearNs1134 B' := ((convex_measure_iff_lem_102 (E := B') (E' := Z)).1 h_step_hyp_11636).1
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hM : Fintype.card (ArtinGaloisNs1314 Φ β r) = 0 := Fintype.card_eq_zero
    have hH : H B' = 0 := by
      rw [log_card_eq_lem_12 h_step_hyp_13554, Fintype.card_pi]
      simp
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ^ 2 = H B' := convex_measure_eq_lem_5852 h_step_hyp_13554.1
    rw [hH] at h2
    have hn : dist (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
    rw [dist_eq_zero.1 hn, convex_measure_eq_zero_lem_128, hM]
    simp
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hR.env.polynomial_rings_exists_lem_300
  have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ sc.T := mvpoly_poly_supp_mem_lem_114.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_5458
  have h_mem_hyp_2734 : (1000 : ℝ) ≤ sc.T := by
    refine le_trans ?_ val_fld_5458
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_le_hyp_13114 : (4 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 243).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) val_fld_5458
  clear val_fld_5458
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_step_hyp_29554 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.prop_fld_500
  have hM1 : (1 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by exact_mod_cast Fintype.card_pos
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by linarith
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_le_hyp_8374 : (0 : ℝ) < artinGaloisDef_686 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne artinGaloisDef_686)
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h_le_hyp_11248 : (Q : ℝ) ≤ MatrixLinearNs900 := by
    have h4 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 := by
      have ha : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r := one_le_pow₀ (by norm_num)
      have hb : (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ convexMeasureDef_68 β r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) h_ne_zero_hyp_2010
    calc (Q : ℝ) = 1 * Q := by ring
      _ ≤ 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h4 h_ne_zero_hyp_604.le
      _ ≤ MatrixLinearNs900 := h_le_hyp_8790
  have h_le_hyp_1844 : (artinGaloisDef_686 : ℝ) * sc.T ^ 10 ≤ Q := by
    have e : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
    have h : sc.T ^ (10 : ℝ) * artinGaloisDef_686 ≤ Q := h_det_ne_zero_hyp_2
    rw [e] at h
    rw [mul_comm]
    exact h
  have h_le_hyp_11168 : (artinGaloisDef_686 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right h_le_hyp_8374.le h_ne_zero_hyp_2010) h_le_hyp_1844
  have h_log_le_hyp_576 : Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_hyp_58926.trans hR.prop_fld_1702
  have h_le_hyp_1918 : Real.log Q ≤ US := (Real.log_le_log h_ne_zero_hyp_604 h_le_hyp_11248).trans h_step_hyp_58926
  have h_log_hyp_64 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_hyp_1918.trans hR.prop_fld_1702
  have h_log_le_hyp_938 : Real.log artinGaloisDef_686 ≤ US := (Real.log_le_log h_le_hyp_8374 h_le_hyp_11168).trans h_le_hyp_1918
  have h_log_le_hyp_998 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have h_eq_hyp_4784 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY val_fld_2864, mul_pos sc.core_arithmetic_lt_lem_244 h_ne_zero_hyp_604]
  set ρ : ℝ≥0 := (convexMeasureDef_276 β r : ℝ≥0) with h_step_hyp_49854
  have h_le_hyp_10326 : (1 : ℝ) ≤ (ρ : ℝ) := by
    have : 1 ≤ convexMeasureDef_276 β r := by have := hN.prop_fld_2116; unfold convexMeasureDef_276; omega
    rw [h_step_hyp_49854]
    exact_mod_cast this
  have h_lt_hyp_894 : (0 : ℝ) < (ρ : ℝ) := by linarith
  obtain ⟨val_fld_1388, h_step_hyp_40812⟩ := hK hN (hR.mono le_rfl) h_log_le_hyp_1162 h_step_hyp_58926 J
  have hsup := hR.abelian_heights_eq_lem_2442 (IsCoreArithmeticLePred306 η r k₀) (abs_lt_lem_306 η r k₀)
  obtain ⟨Js⟩ := hsup.1 Q h_le_hyp_12914 h_le_hyp_1918
  obtain ⟨h_step_hyp_46276, -⟩ := hsup.2 artinGaloisDef_686 h_step_hyp_18772 h_log_le_hyp_938
  have core_arithmetic_eq_lem_15176 : ∀ u : ℤ, (some (primeDef_168 v) : Node2) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : primeDef_168 v = u := Option.some.inj hu
    subst hu'
    fin_cases v <;> simp [primeDef_168]
  have h_le_hyp_4874 : ((convexMeasureDef_68 β r : ℕ) : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (ConvexMeasureNs1198.exp_le_lem_32 (Φ := Φ) hN).2.trans h_step_hyp_29554
  have h_le_hyp_13352 : ∀ _ _ : ArtinGaloisNs1314 Φ β r, (3 : ℝ) ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ MatrixLinearNs900 := by
    intro _ _
    have complex_analytic_lt_lem_12 : (3 : ℝ) ^ convexMeasureDef_68 β r ≤ 4 ^ convexMeasureDef_68 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpos : 0 ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    nlinarith [mul_le_mul_of_nonneg_right complex_analytic_lt_lem_12 hpos]
  have h_coeff_eq_hyp_48 := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_58 (w := w) (Φ := Φ × Fin (r + 1)) (r := convexMeasureDef_68 β r)
    (Q := fun _ => MatrixLinearNs900) (Q' := fun _ => Q) (g := fun x => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) mvpoly_poly_supp_mem_lem_114
    (some (primeDef_168 v)) core_arithmetic_eq_lem_15176 (2 * r : ℝ≥0) h_le_hyp_4874 val_fld_1388 (fun x => (val_fld_1388 x).convex_measure_eq_lem_2594) (fun x => (val_fld_1388 x).le_one) h_le_hyp_13352
    (fun _ => h_eq_hyp_4784) (fun _ => h_log_le_hyp_576) h_step_hyp_29554
  have h_eq_hyp_4996 : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : towerBound → ArtinGaloisNs1314 Φ β r → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
      tensorLiouvilleDef_126 (CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n (CoreArithmeticNs32.IsZmodEqPred6 (2 * r : ℝ≥0)
               (fun x : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) E (some (primeDef_168 v)))
               (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B') ≤
        (ρ : ℝ) * tensorLiouvilleDef_126 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun _ => (IsCoreArithmeticLePred306 η r k₀).convex_measure_eq_lem_2594 h η) E)
          (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B') + 0 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B') := by
    intro P _ h7 E hE
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hle : ∀ (φ : Φ × Fin (r + 1)) (i : Fin (convexMeasureDef_68 β r + 1)) m μ,
        CoreArithmeticNs32.IsZmodEqPred6 (2 * r : ℝ≥0) (fun x : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ ≤
          (ρ • (IsCoreArithmeticLePred306 η r k₀).convex_measure_eq_lem_2594 h η) m μ := by
      intro φ i m μ
      have e1 := (ConvexMeasureNs398.convex_measure_prop_lem_758 hN hN.prop_fld_2116 (φ.2 : ℕ)).1
      have e2 := (ConvexMeasureNs398.convex_measure_prop_lem_758 hN hN.prop_fld_2116 (φ.2 : ℕ)).2
      have e : CoreArithmeticNs32.IsZmodEqPred6 (2 * r : ℝ≥0)
          (fun x : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ =
          ρ * (ConvexMeasureNs398 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ (φ.2 : ℕ)) (i : ℕ)).convex_measure_eq_lem_2594 h η m μ := by
        rw [show CoreArithmeticNs32.IsZmodEqPred6 (2 * r : ℝ≥0) (fun x : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ =
          CoreArithmeticNs32.IsZmodEqPred6 (Φ := Unit) (r := convexMeasureDef_68 β r) (2 * r : ℝ≥0)
            (fun b => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (φ.2 : ℕ) (b.2 : ℕ)) () from rfl, e1, e2]
        rfl
      rw [e]
      show ρ * _ ≤ ρ * _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594]
      split_ifs
      · exact core_arithmetic_prop_lem_2998 hN.prop_fld_1722 hN.prop_fld_2116 hN.val_fld_6058 (φ, i) m _
      · exact le_rfl
    have h_ncard_lt_hyp := matrix_linear_prop_of_prime_zmod_lem_2 (w := w) P h7 sc.n
      (CoreArithmeticNs32.IsZmodEqPred6 (2 * r : ℝ≥0) (fun x : ArtinGaloisNs1314 Φ β r => ConvexMeasureNs398.convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (fun φ i => ConvexMeasureNs1910.smul (val_fld_1388 (φ, i)).convex_measure_eq_lem_2594 _) (Js.convex_measure_eq_lem_2594.smul ρ) hle hE (primeDef_168 v) h_step_hyp_13554.1
    have hm : Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun _ => ρ • (IsCoreArithmeticLePred306 η r k₀).convex_measure_eq_lem_2594 h η) E =
        ρ • Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun _ => (IsCoreArithmeticLePred306 η r k₀).convex_measure_eq_lem_2594 h η) E :=
      Cone.convex_measure_eq_of_zmod_lem_190 (w.sys P h7) (fun _ => Js.convex_measure_eq_lem_2594) ρ hE
    rw [hm, convex_measure_eq_lem_1146] at h_ncard_lt_hyp
    linarith
  have h_le_hyp_3030 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg val_fld_2864.le _
  have val_fld_3886 : ConvexMeasureNs1482.tendstoDef sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold ConvexMeasureNs1482.tendstoDef; congr 1; norm_num
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 243 : ℝ) := by
    have h1 : (4 : ℝ) ^ ((243 : ℕ) : ℝ) ≤ sc.T := by
      rw [Real.rpow_natCast]
      exact h_le_hyp_13114
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 243)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have h_le_hyp_14272 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 / 4 := by
    rw [val_fld_3886, Real.rpow_neg val_fld_2864.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hD := ConvexMeasureNs120.convex_measure_prop_of_log_prime_lem_12 (w := w) mvpoly_poly_supp_mem_lem_114 h_step_hyp_29554 (fun _ : ArtinGaloisNs1314 Φ β r => Js) h_step_hyp_46276 h_le_hyp_1844 h_log_hyp_64 h_step_hyp_34450
    h_coeff_eq_hyp_48 h_le_hyp_3030 h_le_hyp_14272 (by positivity : (0 : ℝ) ≤ (ρ : ℝ)) le_rfl h_step_hyp_11636 h_eq_hyp_4996
  set X : towerBound → CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q) := fun o => IsZmodZmodEqPred20 (B' o) (Z o) with h_step_hyp_53260
  have hX : MatrixLinearNs1134 X := ConvexMeasureNs146.convex_measure_eq_of_zmod_lem_468 h_step_hyp_11636 (fun z α => ((z α).val : ZMod Q))
  set ξ := CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)
    with hξ
  have h_step_hyp_47996 : MatrixLinearExpansionNs (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (ξ.smul ρ⁻¹)
      ((ρ⁻¹ : ℝ≥0) * ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))) :=
    MatrixLinearExpansionNs.smul _ (CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 _ _ h_step_hyp_40812)
  have hd := h_step_hyp_47996 X hX
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' with hF
  have hn2 : norm_integral_eq_of_measurable_lem F ^ 2 = H B' := convex_measure_eq_lem_5852 h_step_hyp_13554.1
  have hH : H B' = Fintype.card (ArtinGaloisNs1314 Φ β r) * Real.log Q := by
    rw [log_card_eq_lem_12 h_step_hyp_13554, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ, Nat.cast_pow,
      Real.log_pow]
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem F = Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) * Real.log Q) := by
    rw [← hH, ← hn2, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have L := CoreArithmeticNs3666.convex_measure_le_lem_66 F ((convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X)
    ((ξ.smul ρ⁻¹).Y X)
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 F, CoreArithmeticNs3666.convex_measure_eq_lem_500 F] at L
  have L' := sub_le_iff_le_add'.mp L
  have hx₁ : tensorLiouvilleDef_126 ((ξ.smul ρ⁻¹).Y X) F = ((ρ⁻¹ : ℝ≥0) : ℝ) * tensorLiouvilleDef_126 (ξ.Y X) F := convex_measure_eq_lem_1146 _ _ _
  have hρr : ((ρ : ℝ≥0) : ℝ) = (convexMeasureDef_276 β r : ℝ) := by rw [h_step_hyp_49854]; simp
  have hdist : dist ((convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X)
      ((ξ.smul ρ⁻¹).Y X) ≤ ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    refine hd.trans (le_of_eq ?_)
    have hr0 : (convexMeasureDef_276 β r : ℝ) ≠ 0 := by rw [← hρr]; linarith
    rw [NNReal.coe_inv, hρr]
    field_simp
  set S := Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) * Real.log Q) with h_step_hyp_43226
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with h_step_hyp_22732
  set u := sc.T ^ (1 / 2000 : ℝ) with hu
  clear_value S
  clear_value M u
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg val_fld_2864.le _
  have hu2 : u ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_step_hyp_40234 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt prop_fld_1538
  have h_sqrt_card_eq_hyp_2 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have h_sqrt_le_hyp_82 : 1 ≤ Real.sqrt M := by
    have h := Real.sqrt_le_sqrt hM1
    rwa [Real.sqrt_one] at h
  have h_sqrt_hyp_6 : Real.sqrt M ≤ M := by
    calc Real.sqrt M = Real.sqrt M * 1 := by ring
      _ ≤ Real.sqrt M * Real.sqrt M := mul_le_mul_of_nonneg_left h_sqrt_le_hyp_82 h_sqrt_card_eq_hyp_2
      _ = M := h_step_hyp_40234
  have hS0 : 0 ≤ S := by rw [h_step_hyp_43226]; exact Real.sqrt_nonneg _
  have h_le_hyp_13786 : S ≤ Real.sqrt M * u := by
    rw [h_step_hyp_43226, ← Real.sqrt_sq hu0, ← Real.sqrt_mul prop_fld_1538]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_log_hyp_64.trans_eq hu2.symm) prop_fld_1538)
  have h_le_hyp_14786 : ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 = sc.T ^ (-(2 / 729 : ℝ)) := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    congr 1
    norm_num
  have h_le_hyp_7390 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := sq_nonneg _
  have f2 : ConvexMeasureNs1482.tendstoDef sc 5 * u ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := by
    rw [val_fld_3886, hu, h_le_hyp_14786]; exact convex_measure_le_lem_2254 val_fld_5822 (by norm_num)
  have linear_recurrence_eq_lem_228 : u ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * sc.T := by
    rw [hu, h_le_hyp_14786]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (-(2 / 729 : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T ^ (-(2 / 729 : ℝ)) * sc.T := by rw [Real.rpow_add val_fld_2864, Real.rpow_one]
  have val_fld_2826 : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold ConvexMeasureNs1482.tendstoDef; congr 1; norm_num
  have h_le_hyp_1326 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by rw [val_fld_2826]; exact Real.rpow_nonneg val_fld_2864.le _
  have linear_recurrence_eq_lem_836 : ConvexMeasureNs1482.tendstoDef sc 1 * u ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := by
    rw [val_fld_2826, hu, h_le_hyp_14786]; exact convex_measure_le_lem_2254 val_fld_5822 (by norm_num)
  have linear_recurrence_eq_lem_360 : 1000 * sc.e * sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := by
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := mvpoly_poly_supp_mem_lem_114.2.2
    have h0 : 1000 * sc.e ≤ sc.T * sc.T ^ (-20 : ℝ) := mul_le_mul h_mem_hyp_2734 he sc.polynomial_rings_lt_lem_40.le val_fld_2864.le
    have h1 : 1000 * sc.e * sc.T ≤ sc.T * sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right h0 val_fld_2864.le
    have h2 : sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-18 : ℝ) := by
      rw [show sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) * sc.T ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add val_fld_2864, ← Real.rpow_add val_fld_2864]
      norm_num
    rw [h_le_hyp_14786]
    exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)))
  have a1 : ((ρ⁻¹ : ℝ≥0) : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 5 * S) ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by
    have hri : ((ρ⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv]; exact inv_le_one_of_one_le₀ h_le_hyp_10326
    have polynomial_rings_exists_lem_690 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 * S := mul_nonneg h_le_hyp_3030 hS0
    have c1 := mul_le_mul_of_nonneg_right hri polynomial_rings_exists_lem_690
    have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_left h_le_hyp_13786 h_le_hyp_3030
    have polynomial_rings_eq_lem_4406 : Real.sqrt M * (ConvexMeasureNs1482.tendstoDef sc 5 * u) ≤ Real.sqrt M * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 :=
      mul_le_mul_of_nonneg_left f2 h_sqrt_card_eq_hyp_2
    have polynomial_rings_eq_lem_3516 : Real.sqrt M * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 ≤ M * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 := mul_le_mul_of_nonneg_right h_sqrt_hyp_6 h_le_hyp_7390
    linarith
  have a2 : Real.sqrt M / sc.T * S ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ val_fld_2864]
    have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_left h_le_hyp_13786 h_sqrt_card_eq_hyp_2
    have polynomial_rings_eq_lem_4406 : Real.sqrt M * (Real.sqrt M * u) = M * u := by rw [← mul_assoc, h_step_hyp_40234]
    have c := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_228 prop_fld_1538
    linarith
  have a3 : 1000 * sc.e * sc.T * M ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_360 prop_fld_1538
  have polynomial_rings_le_lem_1128 : S * (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M) ≤ ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * M := by
    have mvpoly_poly_eq_lem_1986 : S * (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M) ≤ Real.sqrt M * u * (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M) :=
      mul_le_mul_of_nonneg_right h_le_hyp_13786 (mul_nonneg h_le_hyp_1326 h_sqrt_card_eq_hyp_2)
    have polynomial_rings_eq_lem_4406 : Real.sqrt M * u * (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M) = M * (ConvexMeasureNs1482.tendstoDef sc 1 * u) := by
      linear_combination (u * ConvexMeasureNs1482.tendstoDef sc 1) * h_step_hyp_40234
    have c := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_836 prop_fld_1538
    linarith
  have h_val_hyp_76 : ((ρ⁻¹ : ℝ≥0) : ℝ) * tensorLiouvilleDef_126 (ξ.Y X) F ≤
      ((ρ⁻¹ : ℝ≥0) : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 5 * S) + Real.sqrt M / sc.T * S + 1000 * sc.e * sc.T * M := by
    have h := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg (ρ⁻¹))
    have hr : ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ) = 1 := by rw [NNReal.coe_inv]; exact inv_mul_cancel₀ h_lt_hyp_894.ne'
    calc ((ρ⁻¹ : ℝ≥0) : ℝ) * tensorLiouvilleDef_126 (ξ.Y X) F ≤ _ := h
      _ = ((ρ⁻¹ : ℝ≥0) : ℝ) * (ConvexMeasureNs1482.tendstoDef sc 5 * S) + (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (Real.sqrt M / sc.T * S) +
          (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (1000 * sc.e * sc.T * M) := by ring
      _ = _ := by rw [hr]; ring
  have h_finrank_le_hyp_74 := mul_le_mul_of_nonneg_left hdist (convex_measure_eq_zero_lem_728 F)
  rw [h_ne_zero_hyp_980] at h_finrank_le_hyp_74 L'
  rw [hx₁] at L'
  have hpos := mul_nonneg h_le_hyp_7390 prop_fld_1538
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226
