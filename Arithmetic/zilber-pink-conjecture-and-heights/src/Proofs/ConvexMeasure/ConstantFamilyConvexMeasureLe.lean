import Proofs.ConvexMeasure.ConstantFamilyAbs
import Proofs.ConvexMeasure.ConvexMeasureCubeNsCubeConvexMeasure696Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
import Proofs.MatrixLinear.ConvexMeasureNs952MatrixLinearMatrixPart2

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConstantFamily
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

namespace ConvexMeasureNs2212
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureCubeNs
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable (S : ConvexMeasureNs860 dep)

theorem convex_measure_le_lem_2672 {t t' : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} (ht : t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (3 * S.P.Δ) S.P.Δ) : matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤ matrixLinearDef_900 (S.abelianHeightsDef_4 t') := by
  rw [core_arithmetic_iff_lem (card_le_lem_928 S)] at ht ht'
  have pos : ∀ β, 0 < IsConvexMeasureLePred64 S β := fun β => one_pos.trans_le (card_le_lem_928 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.convex_measure_le_of_measurable_lem_16 t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.CoreArithmeticNs3504 * IsConvexMeasureLePred64 S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, convex_measure_le_lem_1752 S, S.convex_measure_le_lem_1602, show S.P.N ≤ S.CoreArithmeticNs3504 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.CoreArithmeticNs3504 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

theorem sum_mem_lem_330 (a : ℝ) :
    ∑ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ, matrixLinearDef_900 (S.abelianHeightsDef_4 t) = matrixLinearDef_900 (S.m.a.G.core_arithmetic_prop_lem_12 (IsConvexMeasureIffPred2 S a)) := by
  simpa only [top_inf_eq] using (sum_mem_lem_878 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

theorem card_sum_le_lem_40 : ∑ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (2 * S.P.Δ) S.P.Δ, matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤
    5 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  simp only [inf_comm _ S.card_eq_lem_12]
  rw [← sum_mem_lem_878 S.convex_measure_eq_lem_4630]
  refine le_trans (core_arithmetic_le_lem_1328 (inf_le_inf_left _ (S.m.a.G.matrix_linear_eq_zero_lem_30 ?_))) S.kernel
  intro d hd _ β
  linarith [(convex_measure_le_lem_4012 hd β).2, convex_measure_le_lem_1752 S, S.convex_measure_le_lem_1602, show S.P.N ≤ S.CoreArithmeticNs3504 from Nat.le_ceil _]

theorem card_le_lem_1140 {a : ℝ} (ha : 0 ≤ a) : (card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 := by
  refine (card_prod_le_lem_42 (card_le_lem_928 S) ha (by linarith [S.convex_measure_le_lem_1602])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_4 (by linarith [S.convex_measure_le_lem_1602]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134]) (by linarith [combinatorics_graph_le_lem_22 S, card_le_lem_356 S, S.ok.ε_pos])) S.convex_measure_le_lem_4058.le

theorem card_le_lem_870 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 ≤
      (card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ).card := by
  refine le_trans ?_ (card_prod_le_lem_16 (card_le_lem_928 S) ha (by linarith [S.convex_measure_le_lem_1602]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_2068 _ (by linarith [S.convex_measure_le_lem_1602]) (by linarith [card_le_lem_534 S])
    (by linarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134])) S.convex_measure_le_lem_4058.le

theorem abs_exists_of_card_lem {η : ℝ} (hη : η = (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε) :
    ∃ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (2 * S.P.Δ) S.P.Δ, |matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.P.r / S.prodDef_138| ≤ 5 * η * (S.P.r / S.prodDef_138) ∧
      matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤ 5 * η * (S.P.r / S.prodDef_138) := by
  have hΔ := S.convex_measure_le_lem_1602
  have hN := convex_measure_le_lem_1752 S
  have hb := combinatorics_graph_le_lem_22 S
  have hb₀ := card_le_lem_356 S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 := mul_pos (pow_pos (by linarith) _) S.convex_measure_le_lem_4058
  have total : S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 * (S.P.r / S.prodDef_138) =
      S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := by field_simp [S.convex_measure_le_lem_4058.ne']
  have up : 1 + 2 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138) ≤ (card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ).card :=
    fun a ha => by linarith [card_le_lem_870 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine core_arithmetic_eventually_of_abs_lem (T₂ := card_le_lem_4 (IsConvexMeasureLePred64 S) (3 * S.P.Δ) S.P.Δ) (m := fun t => matrixLinearDef_900 (S.abelianHeightsDef_4 t))
    (k := fun t => matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12)) hV (div_pos S.ok.r_pos S.convex_measure_le_lem_4058) (by linarith) (by linarith) hε
    (by linarith) (fun _ => matrix_le_lem_220 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => convex_measure_le_lem_2672 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [card_le_lem_1140 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, sum_mem_lem_330, hη]
    exact card_le_lem_996 le_rfl (by linarith)
  · rw [total, sum_mem_lem_330, hη]
    exact card_le_lem_398 (by linarith) (by linarith)
  · rw [total]
    refine (card_sum_le_lem_40 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end ConvexMeasureNs2212

theorem card_exists_lem_76 : IsConvexMeasureEqPred176 := by
  intro ι _ _ dep S _
  show ∃ t, S.GeneralPosition t (5 * (13 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) + 1))
  obtain ⟨t, ht, mass, ker⟩ := ConvexMeasureNs2212.abs_exists_of_card_lem S rfl
  rw [ConvexMeasureCubeNs.core_arithmetic_iff_lem (ConvexMeasureCubeNs.card_le_lem_928 S)] at ht
  have back : S.prodDef_138 * (S.P.r / S.prodDef_138) = S.P.r := mul_div_cancel₀ _ S.convex_measure_le_lem_4058.ne'
  have bound : S.prodDef_138 * (5 * ((13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε) * (S.P.r / S.prodDef_138)) =
      5 * (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.convex_measure_le_lem_4058, back]
    exact mul_le_mul_of_nonneg_left mass S.convex_measure_le_lem_4058.le
  · exact (mul_le_mul_of_nonneg_left ker S.convex_measure_le_lem_4058.le).trans_eq bound

section ArtinGaloisNs2456
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem convex_measure_le_lem_1796 {S : ConvexMeasureNs860 dep} {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {C₀ : ℝ} (h : S.GeneralPosition t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos

theorem convex_measure_le_lem_1852 (S : ConvexMeasureNs860 dep) {Z : S.Ω.Sub Unit} (h : S.X.CoreArithmeticNs16 S.P ≤ Z) :
    matrixLinearDef_900 (Z ⊓ S.X.M S.P) - matrixLinearDef_900 (S.X.CoreArithmeticNs98 S.P) ≤ matrixLinearDef_900 (S.m.lift Z) ∧
      matrixLinearDef_900 (S.m.lift Z) ≤ matrixLinearDef_900 (Z ⊓ S.X.M S.P) - matrixLinearDef_900 (S.X.CoreArithmeticNs98 S.P) + 2 * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  have lower := S.m.prop_fld_1546 Z
  have upper := S.m.log_le_lem_776 Z
  rw [inf_eq_right.2 (S.convex_measure_le_lem_1184.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) ≤ S.P.ε * (2 * S.X.convexMeasureDef_642 S.P) :=
    mul_le_mul (by nlinarith [ConvexMeasureNs952.convex_measure_le_lem_1378 S]) S.card_abs_le_lem_104
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.convex_measure_le_lem_1602]) _)) hε.le
  exact ⟨lower, by linarith⟩

theorem convex_measure_eq_lem_2512 (S : ConvexMeasureNs860 dep) : S.X.convexMeasureDef_642 S.P = matrixLinearDef_900 (S.X.M S.P) - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P) := by
  rw [CoreArithmeticNs1034.convexMeasureDef_642, ConvexMeasureNs2062.rel, inf_eq_right.2 S.convex_measure_le_lem_1320]
  rfl
end ArtinGaloisNs2456

theorem convex_measure_eq_lem_7256 : IsConvexMeasureEqPred244 := by
  intro val_fld_2540 ι _ _ dep C₀ S _ t ht
  have count := val_fld_2540 dep
  have hC : 0 ≤ coreArithmeticDef_2748 (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by unfold coreArithmeticDef_2748 coreArithmeticDef_800; positivity
  show |Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P| ≤
    2 * (coreArithmeticDef_2748 (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) + (1 + coreArithmeticDef_2748 (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))) * |C₀| +
      10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) * S.P.ε * S.X.convexMeasureDef_642 S.P
  generalize coreArithmeticDef_2748 (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) = C at hC count ⊢
  obtain ⟨low, up⟩ := count S
  have hC₀ := convex_measure_le_lem_1796 ht
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.card_abs_le_lem_52
  have h_step_hyp_58512 := ConvexMeasureNs952.convex_measure_le_lem_3506 S
  have hε := S.ok.ε_pos
  have hε₁ := ConvexMeasureNs952.convex_measure_le_lem_1378 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ matrixLinearDef_900 (S.abelianHeightsDef_4 t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.log_height_exp_card_exists_lem]
  set V := volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have h_step_hyp_4904 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) * (S.P.ε * (2 * S.X.convexMeasureDef_642 S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_hyp_58512 hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have coeff_exists_of_mvpoly_poly_lem_32 := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith

theorem convex_measure_eq_lem_5222 : IsConvexMeasureEqPred116 := by
  intro val_fld_2540 ι _ _ dep C₀ S _ t ht
  have count := val_fld_2540 dep
  have hC : 0 ≤ coreArithmeticDef_1834 (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by unfold coreArithmeticDef_1834 coreArithmeticDef_800; positivity
  show matrixLinearDef_900 (⊤ : S.m.N.Sub Unit) - matrixLinearDef_900 (((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 ⊔ S.m.lift (S.X.CoreArithmeticNs16 S.P) : S.m.N.Sub Unit) ≤
    (2 * (coreArithmeticDef_1834 (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) + 2 * |C₀| + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) + 2) *
      S.P.ε * S.X.convexMeasureDef_642 S.P
  generalize coreArithmeticDef_1834 (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) = C at hC count ⊢
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := convex_measure_le_lem_1796 ht
  have image := ConvexMeasureNs952.card_ncard_le_lem_20 S t ht.high
  have top := (convex_measure_le_lem_1852 S (le_top (a := S.X.CoreArithmeticNs16 S.P))).2
  have IsPrimeCoeffLtPred := (convex_measure_le_lem_1852 S le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.convex_measure_le_lem_1320] at IsPrimeCoeffLtPred
  have l₂ := (abs_le.1 S.card_abs_le_lem_52).2
  have h_step_hyp_58512 := ConvexMeasureNs952.convex_measure_le_lem_3506 S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have artin_galois_eq_lem_782 : 0 ≤ matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) := sub_nonneg.2 (tendsto_mono_exists_lem_2.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.prodDef_138 * (matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low artin_galois_eq_lem_782
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) * (S.P.ε * (2 * S.X.convexMeasureDef_642 S.P)) := by gcongr
  linarith [convex_measure_eq_lem_2512 S]

theorem convex_measure_le_lem_1952 : IsConvexMeasureEqPred4 := by
  intro tot h_step_hyp_45248 ι _ _ dep C₀ S hS t ht Z hO hM
  have hC₂ : 0 ≤ absDef_356 (absDef dep) C₀ := by unfold absDef_356 coreArithmeticDef_1834 coreArithmeticDef_800; positivity
  show |matrixLinearDef_900 (S.submoduleDef_226 t Z) - (matrixLinearDef_900 Z - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P))| ≤ (absDef_302 (absDef dep) C₀ + absDef_356 (absDef dep) C₀ + 2) * S.P.ε * S.X.convexMeasureDef_642 S.P
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot dep C₀ S hS t ht)
  have abelian_heights_eq_lem_3072 := h_step_hyp_45248 dep C₀ S hS t ht
  have convex_measure_eq_lem_6174 := ConvexMeasureNs952.matrix_linear_eq_of_matrix_lem_436 S.coreArithmeticDef_44 ((S.abelianHeightsDef_4 t).pow _) (S.m.lift Z)
  have below := tendsto_mono_exists_lem_2.monotone (sup_le_sup_left (S.m.mono hO) (((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44))
  have above := tendsto_mono_exists_lem_2.monotone (le_top (a := ((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 ⊔ S.m.lift Z))
  obtain ⟨u₁, tensorLiouvilleDef_56⟩ := convex_measure_le_lem_1852 S (le_top (a := S.X.CoreArithmeticNs16 S.P))
  obtain ⟨z₁, z₂⟩ := convex_measure_le_lem_1852 S hO
  rw [S.m.lift_top, top_inf_eq] at u₁ tensorLiouvilleDef_56
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [card_eq_lem_550] at convex_measure_eq_lem_6174
  have pos : 0 ≤ absDef_356 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.convex_measure_lt_lem_122.le
  rw [ConvexMeasureNs860.submoduleDef_226, abs_le]
  constructor <;> linarith [convex_measure_eq_lem_2512 S]

end Arithmetic2.E.ConstantFamily
