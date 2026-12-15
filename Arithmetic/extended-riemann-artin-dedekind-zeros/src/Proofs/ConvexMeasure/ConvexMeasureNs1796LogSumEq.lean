module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsLeZmodPart2
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1796

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem log_sum_eq_lem_28 {σ : Type} [Fintype σ] [DecidableEq σ] {M : σ → ℕ} [∀ α, NeZero (M α)] {X : towerBound → ArtinDedekindLSeries.CoreArithmeticNs2200.Box M}
    (hX : MatrixLinearNs1134 X) : H X = ∑ α, Real.log (M α) := by
  rw [hX.H]
  simp only [ArtinDedekindLSeries.CoreArithmeticNs2200.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
  exact Real.log_prod fun α _ => by exact_mod_cast NeZero.ne (M α)

theorem card_le_lem_164 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Pl h_step_hyp_49496 σ : Type} [Fintype σ] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H₀ : ℝ} (hC : ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H₀) :
    (Fintype.card σ : ℝ) ≤ sc.T := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  refine hC.card_le.trans ?_
  calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem convex_measure_le_lem_3030 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] {H₀ : ℝ} (hC : ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H₀) {Z : towerBound → ArtinDedekindLSeries.CoreArithmeticNs2200.Box N} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    {X : towerBound → ArtinDedekindLSeries.CoreArithmeticNs2200.Box Q} (hX : MatrixLinearNs1134 X) : H Z + H X ≤ sc.T ^ 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_mem_hyp_1064 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_ne_zero_hyp_118 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := fun α => by
    have val_fld_4070 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h1 := hC.prop_fld_278 α
    have h2 : (N α : ℝ) * 1 ≤ N α * sc.T ^ c := mul_le_mul_of_nonneg_left h_mem_hyp_1064 val_fld_4070.le
    exact Real.log_le_log val_fld_4070 (by linarith)
  have hQ : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_2 α
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : ∑ α, Real.log (N α) ≤ ∑ α, Real.log (Q α) := Finset.sum_le_sum fun α _ => h_ne_zero_hyp_118 α
  have hc := card_le_lem_164 hC
  have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h4 : sc.T * (sc.T / 100) * 2 ≤ sc.T ^ 2 := by nlinarith
  rw [log_sum_eq_lem_28 IsConvexMeasureExistsPred82, log_sum_eq_lem_28 hX]
  linarith

theorem convex_measure_prop_lem_960 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (st : σ → ℕ → ℝ → ℝ≥0) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ) (Z : towerBound → ArtinDedekindLSeries.CoreArithmeticNs2200.Box N) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (B : WittSubspaceNs122) (h_step_hyp_11636 : B.Is Z) {o : ℝ}
    (h_step_hyp_48608 : ∀ B' : towerBound → ArtinDedekindLSeries.CoreArithmeticNs2200.Box Q, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      dist ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
        ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ o)
    (htop : ∀ B' : towerBound → ArtinDedekindLSeries.CoreArithmeticNs2200.Box Q, MatrixLinearNs1134 B' → H Z + H B' ≤ sc.T ^ 2) :
    -(∑ α, IsPrimeSumIntegralNeZeroPred sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) - sc.T * o ≤
      tensorLiouvilleDef_126 ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
  have h_step_hyp_59972 : Setoid.ker Z = B.polynomialRingsDef_42 := h_step_hyp_11636
  obtain ⟨E, I', hd, hE, h_eq_hyp_6382⟩ := disjoint_exists_lem_62 (ArtinDedekindLSeries.CoreArithmeticNs2200.Box Q) B.I
  have h_step_hyp_13554 : MatrixLinearNs1134 (convex_measure_eq_lem_1760 B.g E) := hE.convex_measure_eq_lem_1760 B.g
  have val_fld_2436 : (⟨B.g, I'⟩ : WittSubspaceNs122).Is (convex_measure_eq_lem_1760 B.g E) := by
    have := convex_measure_eq_lem_5722 h_eq_hyp_6382 B.g
    simpa [WittSubspaceNs122.move, WittSubspaceNs122.core_arithmetic_le_lem_6] using this
  have h_step_hyp_57020 : Setoid.ker (convex_measure_eq_lem_1760 B.g E) = (⟨B.g, I'⟩ : WittSubspaceNs122).polynomialRingsDef_42 := val_fld_2436
  have h_le_hyp_1566 : (WittSubspaceNs122.core_arithmetic_le_lem_6 B.I).Is (convex_measure_eq_lem_1760 B.g⁻¹ Z) := by
    have := convex_measure_eq_lem_5722 h_step_hyp_11636 B.g⁻¹
    rwa [disjoint_eq_lem_70] at this
  have hind : Indep (convex_measure_eq_lem_1760 B.g E) Z := by
    have h1 := (convex_measure_prop_of_disjoint_lem_2 (card_eq_lem_652 h_eq_hyp_6382) (card_eq_lem_652 h_le_hyp_1566) hd.symm).convex_measure_eq_lem_1760 B.g
    rwa [convex_measure_eq_lem_930] at h1
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 B.g E) Z) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_13554, IsConvexMeasureExistsPred82, hind⟩
  have hsplit : (WittSubspaceNs122.mk B.g (B.I ∪ I')).MatrixLinearNs30 B ⟨B.g, I'⟩ := ConvexMeasureNs878.convex_measure_prop_of_disjoint_lem_22 B.g hd
  set B' := convex_measure_eq_lem_1760 B.g E with hB'
  set W := w.A.toConvexMeasureNs210 with hW
  set B₀ : WittSubspaceNs122 := WittSubspaceNs122.mk B.g (B.I ∪ I') with hB₀
  set B₂ : WittSubspaceNs122 := ⟨B.g, I'⟩ with hB₂
  set F := IsMvpolyPolyIdealEqZeroPred12 W B' with hF
  set x := (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z with hx
  set y := (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) with hy
  have h_mem_hyp_1056 := hsplit.coreArithmeticDef_324 (W := W)
  have h_step_hyp_21440 : B.top W = IsMvpolyPolyIdealEqZeroPred12 W Z := by
    show W.F (ConvexMeasureNs406.F B.polynomialRingsDef_42) = W.F (ConvexMeasureNs406.F (Setoid.ker Z))
    rw [h_step_hyp_59972]
  have h_eq_hyp_8274 : B₂.top W = F := by
    show W.F (ConvexMeasureNs406.F B₂.polynomialRingsDef_42) = W.F (ConvexMeasureNs406.F (Setoid.ker B'))
    rw [h_step_hyp_57020]
  have h_step_hyp_19940 : B.mvpoly_poly_eq_lem_14 W = F ⊞₂ B₀.mvpoly_poly_eq_lem_14 W := by rw [h_mem_hyp_1056.2.2, h_eq_hyp_8274]
  have h_step_hyp_18170 : B₀.top W = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 B' Z) := by rw [h_mem_hyp_1056.1, h_step_hyp_21440, h_eq_hyp_8274, convex_measure_eq_lem_5090, (convex_measure_eq_zero_lem_1022 hind).1]
  have h_step_hyp_47212 : norm_integral_eq_of_measurable_lem (B₀.top W) ^ 2 ≤ sc.T ^ 2 := by
    rw [h_step_hyp_18170, convex_measure_eq_lem_5852 hP.1]
    have h1 := convex_measure_le_lem_106 h_step_hyp_13554.1 IsConvexMeasureExistsPred82.1
    have h2 := htop B' h_step_hyp_13554
    linarith
  have h_step_hyp_59894 : ConvexMeasureConeNs2 Z x := (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).fix Z IsConvexMeasureExistsPred82
  have hxB : B.ArtinGaloisNs2186 x := ConvexMeasureConeNs2.on h_step_hyp_59894 (Eq.symm h_step_hyp_59972).le
  have hx0 : B₀.ArtinGaloisNs2186 x := hsplit.on hxB
  have val_fld_2760 : B₂.ArtinGaloisNs2186 F := by
    have := (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) B₂).1
    rwa [h_eq_hyp_8274] at this
  have hF0 : B₀.ArtinGaloisNs2186 F := hsplit.symm.on val_fld_2760
  have h_eq_hyp_3362 : B₀.mvpoly_poly_eq_lem_14 W ⊞₂ B₀.top W = 0 := ConvexMeasureNs878.convex_measure_eq_zero_lem_12 B₀
  have matrix_linear_le_lem_250 : tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) (x ⊞₂ F) = tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) x + tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) F :=
    ConvexMeasureNs1122.convex_measure_eq_lem_5946 h_eq_hyp_3362 (ConvexMeasureNs878.convex_measure_eq_zero_lem_62 hx0).symm (ConvexMeasureNs878.convex_measure_eq_zero_lem_62 hF0).symm
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (B₀.mvpoly_poly_eq_lem_14 W) ≤ sc.T := by
    have h1 := (convex_measure_eq_lem_916 h_eq_hyp_3362).1
    have h2 := convex_measure_eq_zero_lem_728 (B₀.mvpoly_poly_eq_lem_14 W)
    have hT : (0 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
    rw [h1] at h_step_hyp_47212
    nlinarith
  have hxF : tensorLiouvilleDef_126 x F = 0 := by
    rw [convex_measure_eq_lem_500]
    have := ConvexMeasureNs878.convex_measure_eq_lem_3396 hind (convex_measure_eq_lem_3042 h_step_hyp_13554.1) (convex_measure_eq_lem_6708 h_step_hyp_13554.1) (closed_abs_eq_lem_2 Z).1.zero h_step_hyp_59894
    simpa using this
  have h1 : tensorLiouvilleDef_126 x F + tensorLiouvilleDef_126 x (B₀.mvpoly_poly_eq_lem_14 W) ≤ tensorLiouvilleDef_126 x (B.mvpoly_poly_eq_lem_14 W) := by
    rw [h_step_hyp_19940]
    exact convex_measure_le_lem_3684 x F _
  have hd' := h_step_hyp_48608 B' hP
  have hlip := abs_le_lem_896 (B₀.mvpoly_poly_eq_lem_14 W) (y ⊞₂ F) (x ⊞₂ F)
  have hnd : norm_integral_eq_of_measurable_lem (B₀.mvpoly_poly_eq_lem_14 W) * dist (y ⊞₂ F) (x ⊞₂ F) ≤ sc.T * o :=
    mul_le_mul h_step_hyp_16176 hd' dist_nonneg (by linarith [sc.artin_galois_le_lem_1846])
  have h2 : tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) y + tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) F ≤ tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) (y ⊞₂ F) := convex_measure_le_lem_3684 _ _ _
  have hV : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_eq_lem_6780 _ hP
  have hS : MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) _ hV
  have matrix_linear_eq_lem_10524 : ∀ α, MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) α :=
    ((convex_measure_iff_lem_316 (E := fun α o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) α)).1 hS).1
  set f : σ → w.A.M.F := fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) α with hf
  have hyf : y = core_arithmetic_prop_lem_1546 Finset.univ f := rfl
  have h4 : ∑ α, tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) (f α) ≤ tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) y := by
    rw [hyf]
    exact abs_sum_le_lem_160 _ Finset.univ f
  have h5 : ∀ α, -IsPrimeSumIntegralNeZeroPred sc.n (st α) - 100 * sc.e * sc.T ^ 2 ≤ tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) (f α) := fun α => by
    rw [convex_measure_eq_lem_500]
    exact CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_84 w (J α) (matrix_linear_eq_lem_10524 α) B₀ h_step_hyp_47212
  have core_arithmetic_eq_lem_23628 : ∑ α, (-IsPrimeSumIntegralNeZeroPred sc.n (st α) - 100 * sc.e * sc.T ^ 2) ≤ ∑ α, tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) (f α) :=
    Finset.sum_le_sum fun α _ => h5 α
  have h7 : ∑ α, (-IsPrimeSumIntegralNeZeroPred sc.n (st α) - 100 * sc.e * sc.T ^ 2) =
      -(∑ α, IsPrimeSumIntegralNeZeroPred sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_dvd_hyp_98 : tensorLiouvilleDef_126 x (B₀.mvpoly_poly_eq_lem_14 W) = tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 W) x := convex_measure_eq_lem_500 _ _
  have h_eq_hyp_32 := (abs_le.1 hlip).2
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1796
