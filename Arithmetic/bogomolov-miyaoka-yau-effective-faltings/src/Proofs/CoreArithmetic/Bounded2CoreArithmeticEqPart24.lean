import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 CoreArithmeticNs82 IsWittSubspaceLePred124)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_436 (hR : CombinatoricsGraphNs294 K dep τ) :
    CoreArithmeticNs82 (fun β : WittSubspaceNs122 dep => ArtinGaloisStruct12 K dep τ (β, false)) fun β => (Sum.inr (β, true) : MatrixLinearNs1568 K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.inj_eq_lem_582 h), fun β β' => ?_⟩
  exact hR.prop_fld_1906 β β' _

omit [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_18212 (hR : CombinatoricsGraphNs294 K dep τ) (ω : ι → ℝ≥0) (β : WittSubspaceNs122 dep)
    (h : ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (h' : top K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) :
    (fun j => (absDef_20 K dep τ + absSumDef_18 K dep τ ω) (ArtinGaloisStruct12 K dep τ (β, false), j)) =
      fun j => (absDef_20 K dep τ + absSumDef_18 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : absSumDef_18 K dep τ ω (ArtinGaloisStruct12 K dep τ (β, false), j) = 0 := (hR.prop_fld_1930 ω).1 (β, false) j
  change absDef_20 K dep τ (ArtinGaloisStruct12 K dep τ (β, false), j) + absSumDef_18 K dep τ ω (ArtinGaloisStruct12 K dep τ (β, false), j) =
    0 + mvpolyPolyDef_720 K dep τ ω ((β, true), j)
  rw [h₁, hR.prop_fld_16 β j]
  simp [mvpolyPolyDef_720, h, h']

theorem core_arithmetic_eq_lem_3456 : IsCoreArithmeticEqPred1728 := by
  intro val_fld_5784 val_fld_5506 val_fld_6054 val_fld_4644 val_fld_2834 A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := val_fld_5784 K dep τ hK hS
  have L := val_fld_5506 K hK R.Z (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1568 K dep))
  have artin_galois_le_lem_3434 := (val_fld_6054 K).1 (MatrixLinearNs1568 K dep)
  have hloc := R.val_fld_160.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.prop_fld_278 (Nat.le_self_pow (by norm_num) _))
  have core_arithmetic_eq_lem_23628 : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.prop_fld_278 (Nat.le_self_pow (by norm_num) _))
  set top : WittSubspaceNs122 dep → MatrixLinearNs1568 K dep := fun β => ArtinGaloisStruct12 K dep τ (β, false)
  set bot : WittSubspaceNs122 dep → MatrixLinearNs1568 K dep := fun β => Sum.inr (β, true)
  have hsep : CoreArithmeticNs82 top bot := core_arithmetic_eq_lem_436 hR
  have h_step_hyp_50916 : ∀ β, WittSubspaceNs18.int (top β) = false ∧ WittSubspaceNs18.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have h_step_hyp_17708 : K.CoreArithmeticNs3162 R.Z (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ + absSumDef_18 K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.coreArithmeticDef_1504 60 + K.coreArithmeticDef_1504 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.val_fld_4074 (R.prop_fld_1918 ω) h2
  have h_step_hyp_6986 : K.CoreArithmeticNs3162 R.Z (coreArithmeticDef_198 top bot (fun _ => (0 : A.CoreArithmeticNs16)) (K.polynomial_rings_eq_lem_4394 _)) (absDef_20 K dep τ + absSumDef_18 K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.coreArithmeticDef_1504 60 + K.coreArithmeticDef_1504 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.wittSubspaceDef_454 top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 h_step_hyp_17708
  have analyticMatrixDef := (artin_galois_le_lem_3434.wittSubspaceDef_454 top bot (fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) hsep).2.2 h_step_hyp_50916 fun _ => 0
  have h_step_hyp_20590 : MatrixLinearNs2764 (convexMeasureDef_90 g R.Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := val_fld_5506 K hK R.Z (coreArithmeticDef_198 top bot (fun _ => (0 : A.CoreArithmeticNs16)) (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1568 K dep)))
  have matrixLinearDef_666 := L₀.carry R.Z (coreArithmeticDef_1942 K dep τ z) _ g _ _ _ 99 1 _ hloc h_step_hyp_20590 analyticMatrixDef h_step_hyp_6986
  have separable_eq_lem_16 : K.CoreArithmeticNs3162 R.Z (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ + absSumDef_18 K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.coreArithmeticDef_1504 60 + K.coreArithmeticDef_1504 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.wittSubspaceDef_454 top bot _ _ _ _ _ _ hsep fun β => ?_).1 matrixLinearDef_666
    by_cases h : z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = 0
    · exact Or.inl (by simp [h, CoreArithmeticNs104.val])
    · have h' := not_or.1 (mt (hz _) h)
      exact Or.inr fun l => (congrArg (core_arithmetic_eq_of_matrix_lem_476 · l) (core_arithmetic_eq_lem_18212 hR ω β (not_not.1 h'.1) (not_not.1 h'.2))).le
  have lin_indep_exists_lem : K.S.ConvexMeasureNs1988 R.Z ((10 : ℕ) * K.π) :=
    ((val_fld_4644 K hK).2 R.Z (matrix_linear_le_lem_4 K dep τ) R.val_fld_160 hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := val_fld_2834 K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ lin_indep_exists_lem separable_eq_lem_16 h_step_hyp_17708 (by norm_num) (by norm_num) core_arithmetic_eq_lem_23628
  have one_le := hK.core_arithmetic_le_lem_5704 (i := 60) (by norm_num)
  have h_deg_hyp_22 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.coreArithmeticDef_1504 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.primePrimeDef_28 q m ω) (R.primePrimeDef_28 q m ω) ≤ m * (7 * K.coreArithmeticDef_1504 60) := by
    unfold CoreArithmeticLawsNs.primePrimeDef_28
    rw [← (A.convex_measure_eq_lem_3856 q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 Chain2.o).1]
    refine ((A.mvpoly_poly_coeff_ne_zero_lem q).core_arithmetic_le_lem_6818 _ _).trans ?_
    rw [ConvexMeasureNs210.convex_measure_eq_lem_4068, ← ConvexMeasureNs210.convex_measure_eq_lem_14, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left h_deg_hyp_22 (Nat.cast_nonneg m)
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_log_supp_eq_hyp_4 : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.IsSchemesCurvesNeZeroPred10.1])
  have hfin : K.L * (7 * K.coreArithmeticDef_1504 60) ≤ K.coreArithmeticDef_1504 10 * K.J := by
    have e₁ := hK.core_arithmetic_le_lem_574 (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.convex_measure_lt_lem_126 73
    have e₃ := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_6186 (K := K) 60
    have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
    calc K.L * (7 * K.coreArithmeticDef_1504 60) = 7 * (K.coreArithmeticDef_1504 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.coreArithmeticDef_1504 73 * K.J := by nlinarith
      _ ≤ K.coreArithmeticDef_1504 10 * K.J := mul_le_mul_of_nonneg_right e₁ matrix_eq_zero_lem_168.le
  calc Real.log (q : ℕ) * dist (g • R.primePrimeDef_28 q m ω) (R.primePrimeDef_28 q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.coreArithmeticDef_1504 60)) := mul_le_mul_of_nonneg_left hν diff_on_diff_exists_lem_8
    _ = (m * Real.log (q : ℕ)) * (7 * K.coreArithmeticDef_1504 60) := by ring
    _ ≤ K.L * (7 * K.coreArithmeticDef_1504 60) := mul_le_mul_of_nonneg_right h_log_supp_eq_hyp_4 (by linarith)
    _ ≤ K.coreArithmeticDef_1504 10 * K.J := hfin

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
