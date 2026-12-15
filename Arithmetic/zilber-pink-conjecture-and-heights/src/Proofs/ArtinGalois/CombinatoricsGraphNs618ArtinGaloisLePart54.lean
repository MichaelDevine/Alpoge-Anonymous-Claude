module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearExpansion
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart43
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLtPart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois196
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe924
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLePart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdeal
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FinrankCardExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1012

theorem artin_galois_le_lem_1700 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (hc : 1 ≤ c) :
    100 ≤ val_fld_3224 ∧ 2 ≤ g.β ∧ 1 ≤ artinGaloisDef_1616 p ∧ artinGaloisDef_1616 p ≤ val_fld_3224 ∧ val_fld_3224⁻¹ ≤ g.η ∧ 0 < g.η ∧ g.η ≤ 1 := by
  have hT := K.prop_fld_1224
  have val_fld_5822 : (1 : ℝ) ≤ val_fld_3224 := by linarith
  have mvpoly_poly_supp_mem_lem_114 : val_fld_3224 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have h_step_hyp_51922 : (1 : ℝ) ≤ sc.T := val_fld_5822.trans mvpoly_poly_supp_mem_lem_114
  have hβ : sc.T ^ c ≤ g.β := K.exp_eventually_lem_18.1.2.2.2.1
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ h_step_hyp_51922 (by omega)
  have hP1 : (1 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hf : artinGaloisDef_1386 p ≤ Fintype.card w.D := by
    have h1 := (ideal_norm_ideal_finrank_le_lem_8 p).2.2
    have h3 : Fintype.card w.D = Module.finrank ℚ L := by exact_mod_cast w.toConvexMeasureReductionNs.finrank_card_exists_lem_4
    rw [h3]
    exact h1
  refine ⟨hT, by linarith, one_le_pow₀ hP1, ?_, K.eta, g.val_fld_6058, g.prop_fld_1322.trans (by norm_num)⟩
  calc artinGaloisDef_1616 p = (artinGaloisDef_310 p : ℝ) ^ (artinGaloisDef_1386 p - 1) := rfl
    _ ≤ (artinGaloisDef_310 p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ val_fld_3224 := K.abs_eq_zero_lem_264

end ArtinGaloisNs1012

theorem artin_galois_le_lem_2580 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834), matrix_linear_eq_lem_3834 ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_eq_hyp_3968 : K.IsArtinGaloisPropPred120 AlgebraicNumbers a, (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 →
    ∀ X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun o γ => X γ o) → norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 ≤ val_fld_3224 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * val_fld_3224 ^ 2 →
      K.SchemesCurvesNs40 (AlgebraicNumbers x) → K.SchemesCurvesNs40 (AlgebraicNumbers y) → (AlgebraicNumbers y : ℝ) * K.Γ ≤ AlgebraicNumbers x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.SchemesCurvesNs40 (AlgebraicNumbers (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (IsLogExpNeZeroPred g (K.iA α₀) (artinGaloisDef_1616 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      IsArtinGaloisEqPred1026 (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * artinGaloisDef_1616 p →
      hi * artinGaloisDef_1616 p ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * lo / 2 →
      tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X))
               (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 fun α => h_eq_hyp_3968.2 (pos α))
                 fun α => X (pos α))) ≤
        tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X))
          (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (Function.update pos α₀ y α)) (K.artin_galois_prop_lem_2710 fun α => h_eq_hyp_3968.2 _)
            fun α => X (Function.update pos α₀ y α))) + val_fld_3224 ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := artin_galois_le_lem_2300 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ h_le_hyp_9256 h_eq_hyp_3968 hcard X hX matrix_linear_exists_lem_288 x y lo hi hxy hσ h_le_hyp_10894
    h_exp_hyp_76 hhi h_sum_hyp_82 h_step_hyp_3070 h_le_hyp_12800 pos hpos h_step_hyp_57970 α₀ hα₀ hy lo' hi' h_eq_hyp_1016 h_step_hyp_19804 h_step_hyp_42934 h_eq_hyp_1618 hq
  obtain ⟨σ₀, _, _, h_step_hyp_47426, _, _, h_step_hyp_44734, _, _, N, _, h_step_hyp_47204, _, C, _, _, S, hT, hC, hΦ, hu, hu', h_step_hyp_32778, h_mem_hyp_1912, h_le_hyp_12514, h_le_hyp_1440,
    h_step_hyp_866, h_eq_hyp_8224, h_eq_hyp_6986⟩ := hB c hc cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ h_le_hyp_9256 h_eq_hyp_3968 hcard X hX matrix_linear_exists_lem_288 x y lo hi hxy hσ
    h_le_hyp_10894 h_exp_hyp_76 hhi h_sum_hyp_82 h_step_hyp_3070 h_le_hyp_12800 pos hpos h_step_hyp_57970 α₀ hα₀ hy lo' hi' h_eq_hyp_1016 h_step_hyp_19804 h_step_hyp_42934 h_eq_hyp_1618 hq
  obtain ⟨h_le_hyp_13692, h_le_hyp_1730, h_step_hyp_9322, h_step_hyp_55370, h_step_hyp_44966, h_lt_hyp_1032, h_le_hyp_6070⟩ := ArtinGaloisNs1012.artin_galois_le_lem_1700 K (by omega)
  have h_le_hyp_15048 : 0 ≤ lo := by linarith
  have h_step_hyp_36950 : 2 ≤ hi := by linarith
  have val_fld_2864 : 0 < val_fld_3224 := by linarith
  have h_ne_zero_hyp_604 : 0 ≤ artinGaloisDef_1616 p := by linarith
  have hτ : S.E.MatrixLinearNs2022.τ = S.D.MatrixLinearNs2022.τ := h_mem_hyp_1912.trans h_step_hyp_32778.symm
  have matrix_linear_eq_lem_5150 : 1 ≤ Real.exp g.η := Real.one_le_exp h_lt_hyp_1032.le
  have h_exp_le_hyp_14 : Real.exp g.η ≤ val_fld_3224 :=
    (Real.exp_le_exp.mpr h_le_hyp_6070).trans (by linarith [Real.exp_one_lt_d9])
  have h_card_le_hyp_202 : val_fld_3224 ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_ne_zero_hyp_1696 : 0 ≤ g.β := by linarith
  have h_le_hyp_11732 : artinGaloisDef_1616 p * hi ≤ g.β * val_fld_3224 ^ 3 := by
    calc artinGaloisDef_1616 p * hi ≤ val_fld_3224 * (g.β * val_fld_3224 ^ 2) := mul_le_mul h_step_hyp_55370 hhi (by linarith) val_fld_2864.le
      _ = g.β * val_fld_3224 ^ 3 := by ring
  set IsFinrankExistsPred28 : ℝ≥0 := lo.toNNReal with h_step_hyp_58630
  set HI : ℝ≥0 := (artinGaloisDef_1616 p * hi).toNNReal with h_step_hyp_20564
  have h_step_hyp_52242 : (IsFinrankExistsPred28 : ℝ) = lo := Real.coe_toNNReal _ h_le_hyp_15048
  have h_prod_mem_hyp_26 : (HI : ℝ) = artinGaloisDef_1616 p * hi := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_604 (by linarith))
  have h_le_hyp_4914 : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, h_prod_mem_hyp_26, NNReal.coe_one]; nlinarith
  have h_le_hyp_10156 : (IsFinrankExistsPred28 : ℝ) ≤ g.β * S.val_fld_3224 ^ 2 := by rw [h_step_hyp_52242, hT]; linarith
  have matrix_eq_zero_lem_168 := S.artin_galois_prop_lem_504 hτ IsFinrankExistsPred28 HI (by rw [h_step_hyp_52242, h_le_hyp_12514]) h_le_hyp_10156 h_le_hyp_4914
    (by rw [h_prod_mem_hyp_26, h_le_hyp_1440]; exact le_mul_of_one_le_left (by linarith) h_step_hyp_9322)
    (by rw [h_prod_mem_hyp_26]; exact h_le_hyp_11732.trans (mul_le_mul_of_nonneg_left h_card_le_hyp_202 h_ne_zero_hyp_1696))
  have h_step_hyp_46212 := S.jump S.D.polynomialRingsDef_44 IsFinrankExistsPred28 HI S.D.mvpolyPolyProdDef_8 S.D.sumDef_106 matrix_eq_zero_lem_168 (by rw [h_step_hyp_52242]; exact h_le_hyp_10894) h_le_hyp_10156 (by rw [h_step_hyp_52242, h_step_hyp_866])
    (by rw [h_step_hyp_52242, h_eq_hyp_8224]; exact h_exp_hyp_76.trans (le_mul_of_one_le_left (by linarith) matrix_linear_eq_lem_5150)) h_le_hyp_4914
    (by rw [h_prod_mem_hyp_26, h_eq_hyp_6986, mul_comm]; exact h_eq_hyp_1618)
    (by rw [h_prod_mem_hyp_26]; exact h_le_hyp_11732.trans (mul_le_mul_of_nonneg_left h_card_le_hyp_202 h_ne_zero_hyp_1696)) (by rw [h_prod_mem_hyp_26, hT]; exact h_le_hyp_11732)
    (by rw [h_prod_mem_hyp_26, h_step_hyp_52242, hC, mul_comm (artinGaloisDef_1616 p) hi]; exact_mod_cast hq)
  have hswap := S.artin_galois_le_of_exp_lem_12 hτ (by rw [hT]; exact h_step_hyp_44966) h_le_hyp_6070
    (by rw [h_le_hyp_1440, h_eq_hyp_8224, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] <;> exact le_rfl)
    (by rw [h_eq_hyp_8224, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; linarith)
    (by
      rw [h_eq_hyp_8224, hT]
      calc Real.exp g.η * hi ≤ val_fld_3224 * (g.β * val_fld_3224 ^ 2) := mul_le_mul h_exp_le_hyp_14 hhi (by linarith) val_fld_2864.le
        _ = g.β * val_fld_3224 ^ 3 := by ring)
  have hcomm : tensorLiouvilleDef_126 S.D.polynomialRingsDef_44 S.E.polynomialRingsDef_44 = tensorLiouvilleDef_126 S.E.polynomialRingsDef_44 S.D.polynomialRingsDef_44 := by unfold CoreArithmeticNs3666.tensorLiouvilleDef_126; rw [dist_comm]; ring
  have h2 := core_arithmetic_le_lem_4482 (val_fld_3224 := val_fld_3224) (by linarith)
  have key : tensorLiouvilleDef_126 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ tensorLiouvilleDef_126 (S.Φ S.D.c₀) (w.primeDef_126 p S.u') + val_fld_3224 ^ (-30 : ℤ) := by
    rw [hT] at h_step_hyp_46212 hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

theorem artin_galois_le_lem_3522 (hH : IsExpGaloisExistsPred L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834), matrix_linear_eq_lem_3834 ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_eq_hyp_3968 : K.IsArtinGaloisPropPred120 AlgebraicNumbers a, (Fintype.card ν : ℝ) ≤ val_fld_3224 ^ 4 →
    ∀ X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), MatrixLinearNs1134 (fun o γ => X γ o) → norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 ≤ val_fld_3224 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * val_fld_3224 ^ 2 →
      K.SchemesCurvesNs40 (AlgebraicNumbers x) → K.SchemesCurvesNs40 (AlgebraicNumbers y) → (AlgebraicNumbers y : ℝ) * K.Γ ≤ AlgebraicNumbers x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.SchemesCurvesNs40 (AlgebraicNumbers (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (IsLogExpNeZeroPred g (K.iA α₀) (artinGaloisDef_1616 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      IsArtinGaloisEqPred1026 (g := g) a x y 1 lo hi → lo ≤ lo' → artinGaloisDef_1616 p * hi ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * artinGaloisDef_1616 p →
      tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X))
               (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 fun α => h_eq_hyp_3968.2 (pos α))
                 fun α => X (pos α))) ≤
        tensorLiouvilleDef_126 (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X))
          (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (Function.update pos α₀ y α)) (K.artin_galois_prop_lem_2710 fun α => h_eq_hyp_3968.2 _)
            fun α => X (Function.update pos α₀ y α))) + val_fld_3224 ^ (-30 : ℤ) := by
  obtain ⟨c₀, hc₀, hB⟩ := artin_galois_le_lem_1704 hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ h_le_hyp_9256 h_eq_hyp_3968 hcard X hX matrix_linear_exists_lem_288 x y lo hi hxy hσ h_le_hyp_10894
    h_exp_hyp_76 hhi h_sum_hyp_82 h_step_hyp_3070 h_le_hyp_12800 pos hpos h_step_hyp_57970 α₀ hα₀ hy lo' hi' h_eq_hyp_1016 h_step_hyp_19804 h_step_hyp_30844 hq h_eq_hyp_1618
  obtain ⟨σ₀, _, _, h_step_hyp_47426, _, _, h_step_hyp_44734, _, _, N, _, h_step_hyp_47204, _, C, _, _, S, hT, hC, hΦ, hu, hu', h_step_hyp_32778, h_mem_hyp_1912, h_le_hyp_12514, h_le_hyp_1440,
    h_step_hyp_866, h_eq_hyp_8224, h_eq_hyp_6986, hQ⟩ := hB c hc cF hcF w sc g val_fld_3224 σ p κ K ν AlgebraicNumbers a matrix_linear_eq_lem_3834 Λ h_le_hyp_9256 h_eq_hyp_3968 hcard X hX matrix_linear_exists_lem_288 x y lo hi hxy hσ
    h_le_hyp_10894 h_exp_hyp_76 hhi h_sum_hyp_82 h_step_hyp_3070 h_le_hyp_12800 pos hpos h_step_hyp_57970 α₀ hα₀ hy lo' hi' h_eq_hyp_1016 h_step_hyp_19804 h_step_hyp_30844 hq h_eq_hyp_1618
  obtain ⟨h_le_hyp_13692, h_le_hyp_1730, h_step_hyp_9322, h_step_hyp_55370, h_step_hyp_44966, h_lt_hyp_1032, h_le_hyp_6070⟩ := ArtinGaloisNs1012.artin_galois_le_lem_1700 K (by omega)
  have h_le_hyp_15048 : 0 ≤ lo := by linarith
  have h_exp_hyp_66 : 2 ≤ lo := by linarith
  have val_fld_2864 : 0 < val_fld_3224 := by linarith
  have h_ne_zero_hyp_604 : 0 ≤ artinGaloisDef_1616 p := by linarith
  have hem : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h_lt_hyp_1032.le)
  have h_step_hyp_18046 : 49 / 50 ≤ Real.exp (-g.η) := by
    have := Real.add_one_le_exp (-g.η); linarith [g.prop_fld_1322]
  have h_card_le_hyp_202 : val_fld_3224 ^ 3 ≤ sc.T ^ 2 := by
    rw [K.T_eq, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_ne_zero_hyp_1696 : 0 ≤ g.β := by linarith
  have h_le_hyp_11732 : artinGaloisDef_1616 p * hi ≤ g.β * val_fld_3224 ^ 3 := by
    calc artinGaloisDef_1616 p * hi ≤ val_fld_3224 * (g.β * val_fld_3224 ^ 2) := mul_le_mul h_step_hyp_55370 hhi (by linarith) val_fld_2864.le
      _ = g.β * val_fld_3224 ^ 3 := by ring
  set IsFinrankExistsPred28 : ℝ≥0 := lo.toNNReal with h_step_hyp_58630
  have h_step_hyp_52242 : (IsFinrankExistsPred28 : ℝ) = lo := Real.coe_toNNReal _ h_le_hyp_15048
  have h_le_hyp_10156 : (IsFinrankExistsPred28 : ℝ) ≤ g.β * S.val_fld_3224 ^ 2 := by rw [h_step_hyp_52242, hT]; linarith
  have matrix_eq_zero_lem_168 := S.artin_galois_prop_lem_2680 h_step_hyp_32778 hQ IsFinrankExistsPred28 (by rw [h_step_hyp_52242, h_le_hyp_12514]) h_le_hyp_10156 (by rw [h_le_hyp_1440]; linarith)
  rw [h_le_hyp_1440] at matrix_eq_zero_lem_168
  set HI : ℝ≥0 := (artinGaloisDef_1616 p * hi).toNNReal with h_step_hyp_20564
  have h_prod_mem_hyp_26 : (HI : ℝ) = artinGaloisDef_1616 p * hi := Real.coe_toNNReal _ (mul_nonneg h_ne_zero_hyp_604 (by linarith))
  have h_le_hyp_4914 : 1 ≤ HI := by
    rw [← NNReal.coe_le_coe, h_prod_mem_hyp_26, NNReal.coe_one]; nlinarith
  have h_step_hyp_27092 : Real.exp (-g.η) * lo * artinGaloisDef_1616 p ≤ artinGaloisDef_1616 p * hi := by
    calc Real.exp (-g.η) * lo * artinGaloisDef_1616 p ≤ 1 * hi * artinGaloisDef_1616 p :=
          mul_le_mul_of_nonneg_right (mul_le_mul hem h_exp_hyp_76 h_le_hyp_15048 zero_le_one) h_ne_zero_hyp_604
      _ = artinGaloisDef_1616 p * hi := by ring
  have h_step_hyp_46212 := S.jump S.artinGaloisDef_196 IsFinrankExistsPred28 HI S.D.mvpolyPolyProdDef_8 S.D.sumDef_106 matrix_eq_zero_lem_168 (by rw [h_step_hyp_52242]; exact h_le_hyp_10894) h_le_hyp_10156 (by rw [h_step_hyp_52242, h_step_hyp_866])
    (by rw [h_step_hyp_52242, h_eq_hyp_8224]; exact h_step_hyp_30844) h_le_hyp_4914
    (by rw [h_prod_mem_hyp_26, h_eq_hyp_6986]; exact h_eq_hyp_1618.trans h_step_hyp_27092)
    (by rw [h_prod_mem_hyp_26]; exact h_le_hyp_11732.trans (mul_le_mul_of_nonneg_left h_card_le_hyp_202 h_ne_zero_hyp_1696)) (by rw [h_prod_mem_hyp_26, hT]; exact h_le_hyp_11732)
    (by rw [h_prod_mem_hyp_26, h_step_hyp_52242, hC]; exact_mod_cast hq)
  have hswap := S.artin_galois_le_of_exp_lem_4 h_step_hyp_32778 hQ (by rw [hT]; exact h_step_hyp_44966) h_le_hyp_6070 (by rw [h_eq_hyp_6986, h_le_hyp_12514]; exact h_eq_hyp_1618)
    (by
      rw [h_le_hyp_12514]
      have h1 : 1 ≤ Real.exp (-g.η) * lo := by nlinarith
      exact one_le_mul_of_one_le_of_one_le h1 h_step_hyp_9322)
    (by
      rw [h_le_hyp_12514, hT]
      calc Real.exp (-g.η) * lo * artinGaloisDef_1616 p ≤ 1 * (g.β * val_fld_3224 ^ 2) * val_fld_3224 :=
            mul_le_mul (mul_le_mul hem (h_exp_hyp_76.trans hhi) h_le_hyp_15048 zero_le_one) h_step_hyp_55370 h_ne_zero_hyp_604 (by positivity)
        _ = g.β * val_fld_3224 ^ 3 := by ring)
  have hcomm : tensorLiouvilleDef_126 (w.primeDef_126 p S.u') (S.Φ S.D.c₀) = tensorLiouvilleDef_126 (S.Φ S.D.c₀) (w.primeDef_126 p S.u') := by
    unfold CoreArithmeticNs3666.tensorLiouvilleDef_126; rw [dist_comm]; ring
  have h2 := core_arithmetic_le_lem_4482 (val_fld_3224 := val_fld_3224) (by linarith)
  have key : tensorLiouvilleDef_126 (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ tensorLiouvilleDef_126 (S.Φ S.D.c₀) (w.primeDef_126 p S.u') + val_fld_3224 ^ (-30 : ℤ) := by
    rw [hT] at h_step_hyp_46212 hswap; linarith
  rw [hΦ, hu, hu'] at key
  exact key

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
