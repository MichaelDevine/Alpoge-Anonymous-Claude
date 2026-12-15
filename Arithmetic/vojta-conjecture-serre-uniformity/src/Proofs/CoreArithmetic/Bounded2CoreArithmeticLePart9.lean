import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_le_lem_5718 (hR : IsCoreArithmeticEqPred2832) (hG : IsCoreArithmeticEqPred3006) (hK' : IsCardSumExistsPred18) (h_step_hyp_29856 : WittSubspaceNs928)
    (hB : CoreArithmeticNs1594) (hD : IsAbsEqZeroPred4) {A : ConvexMeasureReductionNs} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : CoreArithmeticNs104 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : CoreArithmeticLawsNs2 K dep τ) (hK : K.Std)
    (hS : WittSubspaceNs8 K dep τ) (s t : WittSubspaceNs122 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.ConvexMeasureReductionNs2 y ∧ K.TensorLiouvilleNs118 y ∧ K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep s t) y (K.coreArithmeticDef_1504 60) 100 1 ∧
      A.D y ≤ K.affineHeight a.IsMatrixLinearExistsPred640 (G.wt dep s t) + K.coreArithmeticDef_1504 60 * K.lam * K.J ∧ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ K.Q * K.lam ∧
      A.logPrimeDef_12 a.q a.Λ y ≤ 2 * K.coreArithmeticDef_1504 9 * K.lam * K.J := by
  have hN := hK.num
  have h_step_hyp_21180 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).prop_fld_1080 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.core_arithmetic_le_lem_6550]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.witt_subspace_le_of_submodule_lem_4 (by norm_num)
  obtain ⟨y, h_tendsto_hyp_20, hrp, h_le_hyp_2630⟩ := hK' K hK a.F a.IsMatrixLinearExistsPred640 (G.wt dep s t) a.val_fld_160
    (fun α => (a.size α).1) h_step_hyp_21180.card.2.2 hsum
  have sumDef_588 : K.S.ConvexMeasureNs1988 a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.IsMatrixLinearExistsPred640 a.val_fld_160 h_step_hyp_21180.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have h_step_hyp_16176 := (hD K hN a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.coreArithmeticDef_1504 60) (K.coreArithmeticDef_1504 60)
    100 100 1 1 sumDef_588 hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.core_arithmetic_le_lem_4868 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have h_step_hyp_37496 : K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.coreArithmeticDef_1504 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (h_step_hyp_29856 K hN a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))).mono _ y _ _ _ _ _ _ hrp (hN.convex_measure_le_lem_3740 (by norm_num))
      (by norm_num) (hN.core_arithmetic_le_lem_702 10)
  have h_eq_hyp_1620 := a.wittSubspaceDef_534 1 s t y one_pos hst h_step_hyp_37496
  simp only [Nat.cast_one, one_mul] at h_eq_hyp_1620
  have h_le_hyp_4054 : K.coreArithmeticDef_1504 60 ≤ K.lam := (hN.convex_measure_le_lem_3740 (Nat.zero_le 60)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
  have val_fld_4140 : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.core_arithmetic_le_lem_2252, hN.tendsto_eventually_lem_46]
  have h_le_hyp_4292 : K.coreArithmeticDef_1504 60 * K.lam * K.J ≤ K.coreArithmeticDef_1504 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.convex_measure_le_lem_3740 (by norm_num)) hN.tendsto_eventually_lem_46.le) hN.core_arithmetic_le_lem_4924.le
  refine ⟨y, hrp.1.1, h_tendsto_hyp_20, hrp, h_le_hyp_2630, ?_, ?_⟩
  · have := (abs_le.1 h_step_hyp_16176).2
    linarith
  · unfold ConvexMeasureReductionNs.logPrimeDef_12
    linarith

theorem core_arithmetic_eq_lem_18386 : IsCoreArithmeticEqPred2138 := by
  intro hR hG hK' h_step_hyp_29856 hB hD h_step_hyp_32352 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : WittSubspaceNs122 dep → ℝ≥0, ∃ y : A.M.F, A.ConvexMeasureReductionNs2 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.TensorLiouvilleNs118 y ∧ K.CoreArithmeticNs3162 a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (G.wt dep s t) y (K.coreArithmeticDef_1504 60) 100 1 ∧
      A.D y ≤ K.affineHeight a.IsMatrixLinearExistsPred640 (G.wt dep s t) + K.coreArithmeticDef_1504 60 * K.lam * K.J ∧ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ K.Q * K.lam ∧
      A.logPrimeDef_12 a.q a.Λ y ≤ 2 * K.coreArithmeticDef_1504 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := core_arithmetic_le_lem_5718 hR hG hK' h_step_hyp_29856 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (h_step_hyp_32352 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : WittSubspaceNs122 dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.coreArithmeticDef_1504 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.coreArithmeticDef_1504 4 * K.J) ≤ A.MatrixLinearNs1182 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.core_arithmetic_le_lem_5704 (i := 4) (by norm_num)
      linarith
  choose core_arithmetic_eq_of_matrix_lem_476 h_le_hyp_6082 h_step_hyp_418 h_step_hyp_27590 using hl
  exact ⟨⟨x, core_arithmetic_eq_of_matrix_lem_476, hxf, hxr, fun s t b => ⟨h_le_hyp_6082 s t b, h_step_hyp_418 s t b⟩, h_step_hyp_27590⟩⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
