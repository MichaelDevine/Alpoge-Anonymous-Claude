import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

section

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
  change IsConvexMeasureEqZeroPred14 K dep β (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) ≠ _
  exact hR.prop_fld_1906 β β' _

omit [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_18212 (hR : CombinatoricsGraphNs294 K dep τ) (ω : ι → ℝ≥0) (β : WittSubspaceNs122 dep)
    (h : ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) :
    (fun j => (absDef_20 K dep τ + absSumDef_18 K dep τ ω) (ArtinGaloisStruct12 K dep τ (β, false), j)) =
      fun j => (absDef_20 K dep τ + absSumDef_18 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : absSumDef_18 K dep τ ω (ArtinGaloisStruct12 K dep τ (β, false), j) = 0 := (hR.prop_fld_1930 ω).1 (β, false) j
  change absDef_20 K dep τ (ArtinGaloisStruct12 K dep τ (β, false), j) + absSumDef_18 K dep τ ω (ArtinGaloisStruct12 K dep τ (β, false), j) =
    0 + mvpolyPolyDef_720 K dep τ ω ((β, true), j)
  rw [h₁, hR.prop_fld_16 β j]
  simp [mvpolyPolyDef_720, h]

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
    by_cases h : ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => core_arithmetic_eq_of_matrix_lem_476 f l) (core_arithmetic_eq_lem_18212 hR ω β h)
    · refine Or.inl ?_
      simp [hz _ h, CoreArithmeticNs104.val]
  have lin_indep_exists_lem : K.S.ConvexMeasureNs1988 R.Z ((10 : ℕ) * K.π) :=
    ((val_fld_4644 K hK).2 R.Z (matrix_linear_le_lem_4 K dep) R.val_fld_160 hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 CoreArithmeticNs82)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

variable {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem log_le_of_prime_lem_26 (hN : K.CoreArithmeticNs1444) (hS : WittSubspaceNs8 K dep τ) (hR : CombinatoricsGraphNs294 K dep τ)
    {R : CoreArithmeticLawsNs K dep τ} {q : Nat.Primes} {m : ℕ} (hg : CoreArithmeticNs3170 R q m) (l : ι) :
    τ l * K.J ≤ (m * core_arithmetic_le_lem_14 K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * core_arithmetic_le_lem_14 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.combinatorics_graph_mem_of_ideal_lem_6 l
  have hcast : ((m * core_arithmetic_le_lem_14 K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (core_arithmetic_le_lem_14 K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have h_eq_hyp_6500 := hN.IsSchemesCurvesNeZeroPred10.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.core_arithmetic_eq_lem_2562
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.core_arithmetic_eq_lem_16542 K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.core_arithmetic_le_lem_16 hN.core_arithmetic_le_lem_4924.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.core_arithmetic_le_lem_4924.le (hN.core_arithmetic_le_lem_4584 60).le
  have h_le_hyp_4022 : 0 ≤ K.L := hN.core_arithmetic_lt_lem_774.le
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have core_arithmetic_eq_lem_1284 : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have h_lt_hyp_2170 : (0 : ℝ) ≤ core_arithmetic_le_lem_14 K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (core_arithmetic_le_lem_14 K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have polynomial_rings_eq_lem_496 : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have h_le_hyp_5712 : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo h_lt_hyp_2170, mul_le_mul_of_nonneg_right h3 h_le_hyp_5712,
      mul_le_of_le_one_left polynomial_rings_eq_lem_496 core_arithmetic_eq_lem_1284]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) core_arithmetic_eq_lem_1284
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL h_lt_hyp_2170,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) h_le_hyp_4022,
      mul_le_mul_of_nonneg_right hp h_le_hyp_4022]

omit [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_21410 (hR : CombinatoricsGraphNs294 K dep τ) :
    CoreArithmeticNs82 (fun β : WittSubspaceNs122 dep => ArtinGaloisStruct12 K dep τ (β, false)) fun β => (Sum.inr (β, true) : MatrixLinearNs1568 K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.inj_eq_lem_582 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.inj_eq_lem_582
    (show ArtinGaloisStruct12 K dep τ (β, false) = ArtinGaloisStruct12 K dep τ (β', true) from h))).2

private theorem exp_abs_le_of_prime_lem (hN : K.CoreArithmeticNs1444) (hR : CombinatoricsGraphNs294 K dep τ) {R : CoreArithmeticLawsNs K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : CoreArithmeticNs3170 R q m) {z : ι → K.C → ℤ}
    (hz : IsExpAbsLePred8 K q (fun l => m * core_arithmetic_le_lem_14 K τ l) 2 z) (β : WittSubspaceNs122 dep) (I : K.C) :
    |(z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I : ℝ)| * Real.exp (matrix_linear_le_lem_4 K dep (Sum.inr (β, true)) + 2 * K.x * K.r + K.val_fld_6270) ≤
      Real.exp (matrix_linear_le_lem_4 K dep (ArtinGaloisStruct12 K dep τ (β, false))) := by
  have hX : matrix_linear_le_lem_4 K dep (Sum.inr (β, true)) = K.val_fld_6270 := rfl
  have hW : matrix_linear_le_lem_4 K dep (ArtinGaloisStruct12 K dep τ (β, false)) = K.val_fld_610 + (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) * K.L :=
    hR.prop_fld_2016 β _ (hR.combinatorics_graph_mem_of_ideal_lem_6 _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have h_eq_hyp_6500 := hN.IsSchemesCurvesNeZeroPred10.1
  have hzs := hN.IsSchemesCurvesNeZeroPred10.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) := Nat.cast_nonneg _
  have deriv_coeff_nat_deg_le_lem_6 : ((q : ℕ) : ℝ) ^ (m * core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) ≤
      Real.exp ((core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by
    exact_mod_cast hz (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I
  have h2 : (2 : ℝ) ≤ Real.exp K.val_fld_6270 := by linarith [Real.add_one_le_exp K.val_fld_6270]
  calc |(z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) I : ℝ)| * Real.exp (K.val_fld_6270 + 2 * K.x * K.r + K.val_fld_6270)
      ≤ Real.exp K.val_fld_6270 * (Real.exp ((core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12)) * Real.exp (K.val_fld_6270 + 2 * K.x * K.r + K.val_fld_6270) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.val_fld_6270 + (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 +
          (K.val_fld_6270 + 2 * K.x * K.r + K.val_fld_6270)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (K.val_fld_610 + (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

private theorem core_arithmetic_eq_lem_2394 (hN : K.CoreArithmeticNs1444) (Z : MatrixLinearNs1568 K dep × K.C → convexMeasureDef_52) :
    MatrixLinearNs2764 (convexMeasureDef_90 1 Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ 0) Z) K.π := by
  have e1 : convexMeasureDef_90 1 Z = Z := rfl
  have e2 : matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ 0) Z = Z := by
    funext x ω
    simp [matrix_linear_exists_lem_20, coreArithmeticDef_1942, coreArithmeticDef_2272]
  rw [e1, e2]
  simp [MatrixLinearNs2764, PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem, hN.normDef_24.1.le]

private theorem core_arithmetic_prop_lem_3422 (h_eq_hyp_9522 : CoreArithmeticStruct216 K dep τ) {R : CoreArithmeticLawsNs K dep τ} {g : SchemesCurvesNs400}
    {z : ι → K.C → ℤ} {p : ℝ} (h : MatrixLinearNs2764 (convexMeasureDef_90 g R.Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z) p) :
    MatrixLinearNs2764 (convexMeasureDef_90 g R.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) R.F) p := by
  have mvpoly_poly_coeff_eq_lem_106 := Arithmetic2.E.core_arithmetic_eq_lem_19060.2.2.2.2.1 _ _ _ h
    (fun (α : MatrixLinearNs1586 dep × K.C) v => v (Prod.map (ArtinGaloisStruct12 K dep τ) id α))
  have e : matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep z) R.F =
      fun α ω => matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z (Prod.map (ArtinGaloisStruct12 K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (h_eq_hyp_9522.prop_fld_1738 z fun x => R.Z x ω) α).symm
  rw [e]
  exact mvpoly_poly_coeff_eq_lem_106

theorem core_arithmetic_eq_lem_6042 : IsCoreArithmeticEqPred154 := by
  intro h_step_hyp_53930 h_mem_hyp_232 h_card_le_hyp_130 A n ι _ _ K dep τ hN hS R q m hg
  have hR := h_step_hyp_53930 K dep τ hN hS
  have h_eq_hyp_9522 := h_mem_hyp_232 K dep τ hN hS
  refine ⟨fun l => log_le_of_prime_lem_26 hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : SchemesCurvesNs400, IsExpAbsLePred8 K q (fun l => m * core_arithmetic_le_lem_14 K τ l) 2 z →
      MatrixLinearNs2764 (convexMeasureDef_90 g R.Z) (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : IsExpAbsLePred8 K q (fun l => m * core_arithmetic_le_lem_14 K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((h_card_le_hyp_130 K hN).2 R.Z (matrix_linear_le_lem_4 K dep) R.val_fld_160 hR.card.1).2.2
        (fun β : WittSubspaceNs122 dep => ArtinGaloisStruct12 K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) (core_arithmetic_eq_lem_21410 hR) (exp_abs_le_of_prime_lem hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold MatrixLinearNs2764 at hg' ⊢
      exact hg'.trans (by linarith [hN.normDef_24.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : MatrixLinearNs2764 (convexMeasureDef_90 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (matrix_linear_exists_lem_20 (coreArithmeticDef_1942 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact core_arithmetic_eq_lem_2394 hN R.Z
    · exact Classical.choose_spec (hex z) hz
  exact ⟨key, core_arithmetic_prop_lem_3422 h_eq_hyp_9522 key⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)

theorem core_arithmetic_eq_lem_18478 : IsCoreArithmeticEqPred978 := by
  intro matrix_linear_exists_lem_288 artin_galois_le_lem_3434 A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := matrix_linear_exists_lem_288 K.S P (coreArithmeticDef_1100 K dep z) E hP (((artin_galois_le_lem_3434 K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.tensor_liouville_le_lem_2 P).act.hom h).app Unit ((K.S.IsConvexMeasureExistsPred2 (coreArithmeticDef_1100 K dep z) (G.wt dep s t) P E).step b) =
      (K.S.IsConvexMeasureExistsPred2 (coreArithmeticDef_1100 K dep z) (G.wt dep s t) P E).step b
    rw [← ConvexMeasureNs210.convex_measure_eq_lem_2926, ← ConvexMeasureNs210.convex_measure_eq_lem_14, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.tensor_liouville_le_lem_2 P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1716, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.tensor_liouville_le_lem_2 P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_1646, ihx, ihy]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem core_arithmetic_eq_lem_21544 : IsCoreArithmeticEqPred682 := by
  intro val_fld_3890 val_fld_5784 val_fld_3550 core_arithmetic_eq_lem_6156 _ val_fld_4644 val_fld_2834 A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have h_eq_hyp_1620 := a.wittSubspaceDef_534 N s t y hN hst hrp
  have hmid : K.CoreArithmeticNs2922 y := (core_arithmetic_eq_lem_6156 K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have h_eq_hyp_2968 := (val_fld_3890 K.S a.F).rep _ _ y _ _ _ hrp.2
  have h_step_hyp_51998 : K.S.IsMvpolyPolyPropPred200 a.F y (N * K.coreArithmeticDef_1504 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at h_eq_hyp_2968
    exact h_eq_hyp_2968
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
  have val_fld_4140 := hK.convex_measure_eventually_lem_86
  have artin_galois_ne_zero_lem_828 := hK.convex_measure_lt_lem_126 10
  have h_eq_hyp_9720 := hK.convex_measure_lt_lem_126 40
  have h_eq_hyp_8392 := hK.convex_measure_lt_lem_126 50
  have he0 : 0 ≤ (N : ℝ) * K.coreArithmeticDef_1504 50 := mul_nonneg (Nat.cast_nonneg N) h_eq_hyp_8392.le
  have htop := a.top y (N * K.coreArithmeticDef_1504 50) hmid he0 h_step_hyp_51998
  unfold ConvexMeasureReductionNs.logPrimeDef_12 at htop
  have sumDef_588 := ((val_fld_4644 K hK).2 a.F a.IsMatrixLinearExistsPred640 a.val_fld_160 (val_fld_5784 K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.core_arithmetic_le_lem_4868 (show 10 <        59 by norm_num)
  have h_step_hyp_16176 := (val_fld_2834 K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) sumDef_588 hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ N * (9 / 10 * K.Q * K.lam) + N * K.coreArithmeticDef_1504 50 := by
    have hw := ((val_fld_3550 K dep τ hK hS).prop_fld_1080 N s t hst).1
    have := (abs_le.1 h_step_hyp_16176).2
    linarith
  have hQe : (K.Q : ℝ) * K.coreArithmeticDef_1504 10 = K.coreArithmeticDef_1504 9 := hK.core_arithmetic_eq_lem_21514 9
  have h_eq_hyp_7130 : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_1504 50 = K.coreArithmeticDef_1504 39 := hK.core_arithmetic_eq_lem_15244 (by norm_num)
  have h_le_hyp_7904 : K.coreArithmeticDef_1504 50 ≤ K.lam := by
    have := hK.convex_measure_le_lem_3740 (show 0 ≤ 50 by norm_num)
    rwa [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878] at this
  have matrix_linear_le_lem_1420 := hK.core_arithmetic_le_lem_574 (show 9 < 10 by norm_num)
  have h_lt_hyp_1800 := hK.core_arithmetic_le_lem_574 (show 9 < 39 by norm_num)
  have h_lt_hyp_1836 := hK.core_arithmetic_le_lem_574 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) matrix_eq_zero_lem_168.le) (zero_le_one.trans val_fld_4140)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 val_fld_4140
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 matrix_eq_zero_lem_168.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤
      K.coreArithmeticDef_1504 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.coreArithmeticDef_1504 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg artin_galois_ne_zero_lem_828.le matrix_eq_zero_lem_168.le)
  have a2 : K.coreArithmeticDef_1504 10 * K.J * (N * K.coreArithmeticDef_1504 50) ≤ K.coreArithmeticDef_1504 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.coreArithmeticDef_1504 10 * K.J * (N * K.coreArithmeticDef_1504 50) = (K.coreArithmeticDef_1504 10 * K.J * N) * K.coreArithmeticDef_1504 50 := by ring
      _ ≤ (K.coreArithmeticDef_1504 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left h_le_hyp_7904 (mul_nonneg (mul_nonneg artin_galois_ne_zero_lem_828.le matrix_eq_zero_lem_168.le) (Nat.cast_nonneg N))
      _ = K.coreArithmeticDef_1504 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.coreArithmeticDef_1504 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.coreArithmeticDef_1504 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have polynomial_rings_le_lem_1128 : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.coreArithmeticDef_1504 50) =
      K.coreArithmeticDef_1504 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← h_eq_hyp_7130]; ring
  have polynomial_rings_le_lem_1056 : K.coreArithmeticDef_1504 40 * K.J ≤ K.coreArithmeticDef_1504 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 h_eq_hyp_9720.le
  have h_eq_hyp_9614 := mul_le_mul_of_nonneg_right matrix_linear_le_lem_1420 hP0
  have h_eq_hyp_6182 := mul_le_mul_of_nonneg_right h_lt_hyp_1800 hP0
  have h_eq_hyp_6826 := mul_le_mul_of_nonneg_right h_lt_hyp_1836 hP0
  have coreArithmeticDef_306 := mul_nonneg (hK.convex_measure_lt_lem_126 9).le hP0
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem core_arithmetic_eq_lem_4928 : IsCoreArithmeticEqPred420 := by
  intro core_arithmetic_prop_lem_586 convex_measure_eventually_lem_14 IsMvpolyPolyCoeffEventuallyPred A n ι _ _ K dep τ a hK _ w x b hx h_step_hyp_16176 hD
  have IsExpNormAbsExistsPred2 := convex_measure_eventually_lem_14 K hK
  have matrixMatrixDef_282 := IsMvpolyPolyCoeffEventuallyPred K hK a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))
  have SL := core_arithmetic_prop_lem_586 K.S a.F
  obtain ⟨h_step_hyp_41426, hL2, h_lt_hyp_998, h_step_hyp_4592⟩ := hK.core_arithmetic_le_lem_2290
  set L : ℕ := ⌈K.coreArithmeticDef_1504 4⌉₊
  have hx1 : K.ConvexMeasureNs408 1 x := hx.1
  obtain ⟨hfin, val_fld_5684, h_coeff_ne_zero_hyp_14⟩ := hx1
  obtain ⟨⟨hrf, h_sum_eq_hyp_28, h_finrank_le_hyp_54⟩, hrn, -, c, hc1, norm_le_lem_26, h_eq_hyp_4572⟩ :=
    K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.twist.contNormDef a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.convex_measure_eq_lem_7024 hfin val_fld_5684 h_lt_hyp_998
  set r := Heights.ConvexMeasureNs1968.IsCombinatoricsGraphLtPred14 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have norm_le_lem_480 : K.ConvexMeasureNs408 2 r := by
    unfold CoreArithmeticNs104.ConvexMeasureNs408
    refine ⟨hrf, h_sum_eq_hyp_28.mono (by omega), ?_⟩
    have h0 := hK.core_arithmetic_le_lem_4090
    push_cast at h_coeff_ne_zero_hyp_14 ⊢
    linarith
  have h_le_hyp_4116 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (hK.prop_fld_278.trans (Nat.le_self_pow (by norm_num) _))
  have h_step_hyp_10188 : K.CoreArithmeticNs2922 r := IsExpNormAbsExistsPred2.mid 2 r norm_le_lem_480 h_le_hyp_4116
  have h_eq_hyp_1058 := matrixMatrixDef_282.core_arithmetic_prop_lem_586 w x (K.coreArithmeticDef_1504 60) 100 1 hx
  have h_eq_hyp_2670 := SL.comp x (K.coreArithmeticDef_1504 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ)
    (ConvexMeasureNs1968.IsConvexMeasureLePred110 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0)) (ConvexMeasureNs1968.convex_measure_eq_lem_3780 _ _) (ConvexMeasureNs1968.convex_measure_eq_lem_7178 _ _) h_eq_hyp_1058
  have hπ := hK.normDef_24.1
  have hμ := hK.core_arithmetic_le_lem_5734
  have h_le_hyp_9270 := hK.convex_measure_le_lem_26 10
  have h_step_hyp_54028 : K.S.IsMvpolyPolyPropPred200 a.F r (K.coreArithmeticDef_1504 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    SL.mono r _ _ _ _ _ _ h_eq_hyp_2670 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.coreArithmeticDef_1504 60) h_step_hyp_10188 (hK.convex_measure_lt_lem_126 60).le h_step_hyp_54028
  have matrix_eq_zero_lem_168 := hK.core_arithmetic_le_lem_4924
  have val_fld_4140 := hK.convex_measure_eventually_lem_86
  have h_le_hyp_4776 : 0 ≤ K.lam * K.J := by positivity
  have core_arithmetic_eq_lem_2660 : (K.Q : ℝ) * K.coreArithmeticDef_1504 10 = K.coreArithmeticDef_1504 9 := hK.core_arithmetic_eq_lem_21514 9
  have h_eq_hyp_8504 : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 49 := hK.core_arithmetic_eq_lem_15244 (a := 11) (i := 49) (j := 60) rfl
  have witt_subspace_eq_lem_2668 : K.coreArithmeticDef_1504 4 * K.coreArithmeticDef_1504 4 = K.coreArithmeticDef_1504 8 * K.lam := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_2972 (K := K) 4 4
  have core_arithmetic_le_lem_3416 := hK.core_arithmetic_le_lem_574 (i := 9) (j := 40) (by norm_num)
  have h_eq_hyp_8040 := hK.core_arithmetic_le_lem_574 (i := 9) (j := 49) (by norm_num)
  have val_fld_3294 := hK.core_arithmetic_le_lem_574 (i := 8) (j := 9) (by norm_num)
  have matrix_linear_le_lem_512 := hK.convex_measure_lt_lem_126 4
  have h_eq_hyp_1038 := hK.convex_measure_lt_lem_126 10
  have h_eq_hyp_3816 := hK.convex_measure_lt_lem_126 40
  have t1 : K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem r.matrix_linear_eq_lem_3254 ≤ K.coreArithmeticDef_1504 9 * (K.lam * K.J) := by
    calc K.coreArithmeticDef_1504 10 * K.J * norm_integral_eq_of_measurable_lem r.matrix_linear_eq_lem_3254 ≤ K.coreArithmeticDef_1504 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans h_step_hyp_16176) (by positivity)
      _ = (K.Q * K.coreArithmeticDef_1504 10) * (K.lam * K.J) := by ring
      _ = K.coreArithmeticDef_1504 9 * (K.lam * K.J) := by rw [core_arithmetic_eq_lem_2660]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.coreArithmeticDef_1504 60 = K.coreArithmeticDef_1504 49 * (K.lam * K.J) := by
    rw [← h_eq_hyp_8504]; ring
  have matrix_linear_le_lem_2088 : K.coreArithmeticDef_1504 40 * K.J ≤ K.coreArithmeticDef_1504 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left val_fld_4140 (mul_nonneg h_eq_hyp_3816.le matrix_eq_zero_lem_168.le)
    nlinarith
  have matrix_linear_lt_lem_352 : K.coreArithmeticDef_1504 49 * (K.lam * K.J) + K.coreArithmeticDef_1504 40 * (K.lam * K.J) ≤ K.coreArithmeticDef_1504 9 * (K.lam * K.J) := by
    nlinarith
  have matrix_linear_eq_lem_12402 : 4 * (K.coreArithmeticDef_1504 9 * (K.lam * K.J)) ≤ K.coreArithmeticDef_1504 8 * (K.lam * K.J) := by nlinarith
  have prop_fld_1328 : -A.logPrimeDef_12 a.q a.Λ r + A.logPrimeDef_12 a.q a.Λ x ≤ K.coreArithmeticDef_1504 8 * (K.lam * K.J) := by
    have hD' : A.logPrimeDef_12 a.q a.Λ x ≤ 2 * (K.coreArithmeticDef_1504 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast norm_le_lem_26
    linarith [Int.floor_le b]
  · by_contra! hlt
    have h_lt_hyp_890 : (0 : ℝ) < L := by exact_mod_cast h_lt_hyp_998
    have h1 : (L : ℝ) * A.MatrixLinearNs1182 a.q a.Λ (x.step c) < (L : ℝ) * (-(K.coreArithmeticDef_1504 4 * K.J)) :=
      mul_lt_mul_of_pos_left hlt h_lt_hyp_890
    have h2 : (L : ℝ) * (-(K.coreArithmeticDef_1504 4 * K.J)) ≤ K.coreArithmeticDef_1504 4 * (-(K.coreArithmeticDef_1504 4 * K.J)) :=
      mul_le_mul_of_nonpos_right h_step_hyp_41426 (by nlinarith)
    have h3 : K.coreArithmeticDef_1504 4 * (-(K.coreArithmeticDef_1504 4 * K.J)) = -(K.coreArithmeticDef_1504 8 * (K.lam * K.J)) := by
      rw [show K.coreArithmeticDef_1504 4 * (-(K.coreArithmeticDef_1504 4 * K.J)) = -((K.coreArithmeticDef_1504 4 * K.coreArithmeticDef_1504 4) * K.J) by ring, witt_subspace_eq_lem_2668]; ring
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
