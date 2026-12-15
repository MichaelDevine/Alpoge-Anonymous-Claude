import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLe
import Proofs.ConvexMeasure.HeightsConvexMeasureLePart3
import Proofs.CoreArithmetic.Bounded2CoreArithmeticLePart26

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 sumDef_428 CoreArithmeticNs82 IsWittSubspaceLePred124 IsCoreArithmeticExistsPred358)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CoreArithmeticNs122

private theorem core_arithmetic_eq_lem_21376 {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : WittSubspaceNs122 dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 b₀ = l ∧ G.WittSubspaceNs122.coreArithmeticDef_96 b₀ = 0 ∧ ∀ β : WittSubspaceNs122 dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by change 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

private theorem core_arithmetic_prop_lem_3356 {n o : ℕ} (ho : o < n) (i : ℕ) :
    (IsWittSubspaceLePred124 (n := n) o i : Fin n → ℝ≥0) = IsConvexMeasureLtPred16 ⟨o, ho⟩ i := by
  funext j
  unfold IsWittSubspaceLePred124 IsConvexMeasureLtPred16
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

variable {A : ConvexMeasureReductionNs} {n : ℕ}

private theorem artin_galois_mem_lem_22 (K : CoreArithmeticNs104 A n) (c d : K.C → ℤ) : K.val (c + d) = K.val c + K.val d := by
  simp [CoreArithmeticNs104.val, add_mul, Finset.sum_add_distrib]

private theorem artin_galois_eq_zero_lem_6 (K : CoreArithmeticNs104 A n) : K.val (0 : K.C → ℤ) = 0 := by
  simp [CoreArithmeticNs104.val]

private theorem core_arithmetic_ne_lem_58 (K : CoreArithmeticNs104 A n) (m : ℤ) : K.val (Pi.single (∅ : K.C) m) = (m : A.CoreArithmeticNs16) := by
  simp [CoreArithmeticNs104.val, Pi.single_apply, K.prop_fld_1396]

private theorem core_arithmetic_eq_lem_21614 {ι : Type} [DecidableEq ι] (K : CoreArithmeticNs104 A n) {dep : ι → ℕ} {l : ι}
    {b₀ : WittSubspaceNs122 dep} (hb₀ : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 b₀ = l) (huniq : ∀ β : WittSubspaceNs122 dep, G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l → β = b₀)
    (z z' : ι → K.C → ℤ) (c : A.CoreArithmeticNs16) (hoff : ∀ l', l' ≠ l → z' l' = z l')
    (zmodDef_48 : K.val (z' l) = K.val (z l) + c) :
    coreArithmeticDef_198 (fun _ : Unit => ((b₀, false) : MatrixLinearNs1586 dep)) (fun _ => (b₀, true)) (fun _ => c)
      (coreArithmeticDef_1100 K dep z) = coreArithmeticDef_1100 K dep z' := by
  funext x x'
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [coreArithmeticDef_198, coreArithmeticDef_1100, G.matrix_linear_exists_lem]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp only [coreArithmeticDef_198, coreArithmeticDef_1100, G.matrix_linear_exists_lem, hb₀, zmodDef_48, Finset.univ_unique, Finset.sum_singleton,
        ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hl : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ≠ l := fun h => hβ (huniq β h)
      have coeff_ne_zero_of_val_lem : ((b₀, false) : MatrixLinearNs1586 dep) ≠ (β, false) := fun h => hβ (Prod.mk.inj h).1.symm
      simp [coreArithmeticDef_198, coreArithmeticDef_1100, G.matrix_linear_exists_lem, coeff_ne_zero_of_val_lem, hoff _ hl]

private theorem core_arithmetic_le_lem_5408 (X Y : A.M.Sub Unit) : ConvexMeasureNs2062.rel X Y ≤ 1 := by
  have mass : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have h₁ := CoreArithmeticExtendNs4.convex_measure_le_lem_156 X
  have h₂ := CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (X ⊓ Y)
  rw [ConvexMeasureNs2062.rel]
  linarith

private theorem core_arithmetic_le_of_exp_abs_lem (house : WittSubspaceNs340) (K : CoreArithmeticNs104 A n) (hN : K.CoreArithmeticNs1444) (c : K.C → ℤ) (X : ℝ)
    (hX : ∀ I, 0 ≤ X - K.IsTensorLiouvilleLtPred I) (hc : ∀ I, |(c I : ℝ)| ≤ Real.exp (X - K.IsTensorLiouvilleLtPred I)) :
    logHeightFinrankDef_2 (K.val c) ≤ X + 2 * (K.J / K.Q) + 1 := by
  have h_le_hyp_6572 : 0 ≤ K.J / K.Q := div_nonneg hN.core_arithmetic_le_lem_4924.le hN.core_arithmetic_le_lem_6550.le
  have h_step_hyp_61424 : 0 ≤ X := by linarith [hX ∅, (hN.core_arithmetic_le_lem_6738 ∅).1]
  have h_abs_hyp_36 : ∀ I, logHeightFinrankDef_2 ((c I : A.CoreArithmeticNs16) * K.mon I) ≤ X + K.J / K.Q := fun I => by
    have h₁ := (house ((c I : ℤ) : A.CoreArithmeticNs16) (K.mon I)).2.2.1
    have h₂ := (house (0 : A.CoreArithmeticNs16) 0).2.2.2.2.2.2.1 (c I) (X - K.IsTensorLiouvilleLtPred I) (hX I) (hc I)
    have h₃ := hN.field.2.2 I
    linarith
  have hsum := ((house (0 : A.CoreArithmeticNs16) 0).2.2.2.2.2.2.2.2 (fun I => (c I : A.CoreArithmeticNs16) * K.mon I)
    (X + K.J / K.Q) (add_nonneg h_step_hyp_61424 h_le_hyp_6572) h_abs_hyp_36).1
  have hcard : Real.log (Fintype.card K.C + 1) ≤ K.J / K.Q + 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have deriv_coeff_nat_deg_le_lem_6 : ((2 ^ K.r : ℕ) : ℝ) + 1 ≤ Real.exp (K.r + 1) := by
      push_cast
      have h1 : (1 : ℝ) ≤ 2 ^ K.r := one_le_pow₀ (by norm_num)
      calc (2 : ℝ) ^ K.r + 1 ≤ 2 ^ (K.r + 1) := by rw [pow_succ]; linarith
        _ ≤ Real.exp 1 ^ (K.r + 1) := pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (K.r + 1) := by rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
    have := (Real.log_le_iff_le_exp (by positivity)).2 deriv_coeff_nat_deg_le_lem_6
    have hr := hN.field.2.1
    linarith
  simp only [CoreArithmeticNs104.val]
  linarith

private theorem core_arithmetic_le_lem_3424 {K : CoreArithmeticNs104 A n} (hN : K.CoreArithmeticNs1444) {len G IsSubmoduleAbsExistsPred58 r : ℝ}
    (hlen : len ≤ G * IsSubmoduleAbsExistsPred58 * r) (h_ne_zero_hyp_1506 : 0 ≤ G) (h_le_hyp_3070 : G ≤ K.Q * K.lam) (h_le_hyp_4448 : 0 ≤ IsSubmoduleAbsExistsPred58)
    (hlu : IsSubmoduleAbsExistsPred58 ≤ K.val_fld_6270) (hr : r ≤ 1) : len ≤ 3 * K.coreArithmeticDef_1504 2 * K.J := by
  have h_lt_hyp_600 := hN.core_arithmetic_le_lem_4924
  have h_eq_hyp_6500 : K.val_fld_6270 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [hN.IsSchemesCurvesNeZeroPred10.2.1, hN.IsSchemesCurvesNeZeroPred10.2.2.1]
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.coreArithmeticDef_1504 59 * K.J := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    have := (hN.core_arithmetic_le_lem_4584 59).ne'
    field_simp
  have h₁ : G * IsSubmoduleAbsExistsPred58 * r ≤ G * K.val_fld_6270 := by
    have := mul_le_mul_of_nonneg_left hlu h_ne_zero_hyp_1506
    have h0 : 0 ≤ G * IsSubmoduleAbsExistsPred58 := mul_nonneg h_ne_zero_hyp_1506 h_le_hyp_4448
    nlinarith
  have h₂ : G * K.val_fld_6270 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul h_le_hyp_3070 h_eq_hyp_6500 (by linarith [hN.IsSchemesCurvesNeZeroPred10.1]) (mul_nonneg hN.core_arithmetic_le_lem_6550.le hN.tendsto_eventually_lem_46.le)
  have h₃ := mul_le_mul_of_nonneg_right (hN.convex_measure_le_lem_3740 (i := 2) (j := 59) (by norm_num)) h_lt_hyp_600.le
  have h₄ := mul_pos (hN.convex_measure_lt_lem_126 2) h_lt_hyp_600
  linarith

private theorem core_arithmetic_le_lem_6668 {K : CoreArithmeticNs104 A n} (hN : K.CoreArithmeticNs1444) {mid Lw derivCoeffNatDegDef CoreArithmeticNs2824 hg coreArithmeticDef_2634 : ℝ}
    (hk : (1 : ℝ) ≤ K.k) (h0 : 0 ≤ mid) (hL : K.k * K.coreArithmeticDef_1504 4 ≤ Lw)
    (prop_fld_2202 : Lw * mid ≤ K.k * derivCoeffNatDegDef - CoreArithmeticNs2824 + coreArithmeticDef_2634) (hHL : K.k * (hg - 3 * K.coreArithmeticDef_1504 9 * K.lam * K.J) ≤ CoreArithmeticNs2824)
    (h_coeff_ne_zero_hyp_14 : derivCoeffNatDegDef ≤ hg + K.coreArithmeticDef_1504 60 * K.lam * K.J) (ideal_iff_lem_88 : coreArithmeticDef_2634 ≤ K.J) : mid ≤ 5 * K.coreArithmeticDef_1504 5 * K.J := by
  have h_le_hyp_14672 : (0 : ℝ) < K.k := one_pos.trans_le hk
  have h_lt_hyp_600 := hN.core_arithmetic_le_lem_4924
  have mvpoly_poly_tot_deg_le_lem_206 : K.coreArithmeticDef_1504 4 * K.coreArithmeticDef_1504 5 = K.coreArithmeticDef_1504 9 * K.lam := CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_le_lem_2972 4 5
  have h_lt_hyp_160 : K.J ≤ K.k * K.coreArithmeticDef_1504 9 * K.lam * K.J := by
    have h₂ : (1 : ℝ) ≤ K.k * K.coreArithmeticDef_1504 9 * K.lam :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
        (hN.core_arithmetic_le_lem_5704 (by norm_num))) hN.convex_measure_eventually_lem_86
    exact le_mul_of_one_le_left h_lt_hyp_600.le h₂
  have h_le_hyp_4054 : (K.k : ℝ) * (K.coreArithmeticDef_1504 60 * K.lam * K.J) ≤ K.k * (K.coreArithmeticDef_1504 9 * K.lam * K.J) := by
    have h₁ := hN.convex_measure_le_lem_3740 (i := 9) (j := 60) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.tendsto_eventually_lem_46.le) h_lt_hyp_600.le
    exact mul_le_mul_of_nonneg_left h₂ h_le_hyp_14672.le
  have h_eq_hyp_7178 := mul_le_mul_of_nonneg_left h_coeff_ne_zero_hyp_14 h_le_hyp_14672.le
  have h_le_hyp_10040 : (K.k : ℝ) * K.coreArithmeticDef_1504 4 * mid ≤ Lw * mid := mul_le_mul_of_nonneg_right hL h0
  have key : (K.k : ℝ) * K.coreArithmeticDef_1504 4 * mid ≤ (K.k : ℝ) * K.coreArithmeticDef_1504 4 * (5 * K.coreArithmeticDef_1504 5 * K.J) := by
    have e : (K.k : ℝ) * K.coreArithmeticDef_1504 4 * (5 * K.coreArithmeticDef_1504 5 * K.J) = 5 * (K.k * K.coreArithmeticDef_1504 9 * K.lam * K.J) := by
      rw [show (K.k : ℝ) * K.coreArithmeticDef_1504 4 * (5 * K.coreArithmeticDef_1504 5 * K.J) = 5 * (K.k * (K.coreArithmeticDef_1504 4 * K.coreArithmeticDef_1504 5) * K.J) by
        ring, mvpoly_poly_tot_deg_le_lem_206]
      ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key (mul_pos h_le_hyp_14672 (hN.convex_measure_lt_lem_126 4))

private theorem core_arithmetic_prop_lem_2602 {K : CoreArithmeticNs104 A n} (hN : K.CoreArithmeticNs1444)
    {h_eq_hyp_2068 h_step_hyp_22236 h_step_hyp_4064 h_step_hyp_3494 h_step_hyp_44810 G r₁ r₂ d₁ d₂ : ℝ} (t₁ : h_eq_hyp_2068 ≤ h_step_hyp_22236 + h_step_hyp_4064) (t₂ : h_step_hyp_4064 ≤ h_step_hyp_3494 + h_step_hyp_44810)
    (l₁ : h_step_hyp_22236 ≤ G * r₁) (l₂ : h_step_hyp_44810 ≤ G * r₂) (hmid : h_step_hyp_3494 ≤ 5 * K.coreArithmeticDef_1504 5 * K.J)
    (hG : G ≤ K.Q * K.lam * (3 * K.J)) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hd₁ : r₁ ≤ d₁)
    (hd₂ : r₂ ≤ d₂)
    (dA : d₁ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + (1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.coreArithmeticDef_1504 4) / K.lam) +
      1 / (K.Q : ℝ) ^ 60))
    (h_le_hyp_2858 : d₂ ≤ 2 * (1 / (K.Q : ℝ) ^ 32 + 2 * (5 * K.coreArithmeticDef_1504 4) / K.lam + 1 / (K.Q : ℝ) ^ 32 +
      1 / (K.Q : ℝ) ^ 60)) : h_eq_hyp_2068 ≤ 3 * K.coreArithmeticDef_1504 2 * K.J := by
  have h_lt_hyp_600 := hN.core_arithmetic_le_lem_4924
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.core_arithmetic_le_lem_16 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.core_arithmetic_le_lem_16 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hq4 := (hN.core_arithmetic_le_lem_4584 4).ne'
  have h_ne_zero_hyp_608 := hN.tendsto_eventually_lem_46.ne'
  have hr₁' : 2 * (2 * K.coreArithmeticDef_1504 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    field_simp
    ring
  have hr₂' : 2 * (5 * K.coreArithmeticDef_1504 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    field_simp
    ring
  rw [hr₁'] at dA
  rw [hr₂'] at h_le_hyp_2858
  have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
  have hsum : r₁ + r₂ ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by linarith
  have h_le_hyp_10838 : 0 ≤ K.Q * K.lam * (3 * K.J) := by
    have := hN.core_arithmetic_le_lem_6550
    have := hN.tendsto_eventually_lem_46
    positivity
  have h₂ := mul_le_mul hG hsum (add_nonneg hr₁ hr₂) h_le_hyp_10838
  have e : K.Q * K.lam * (3 * K.J) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.coreArithmeticDef_1504 3 * K.J := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    have := (hN.core_arithmetic_le_lem_4584 3).ne'
    field_simp
    ring
  have hfin : 90 * K.coreArithmeticDef_1504 3 * K.J + 5 * K.coreArithmeticDef_1504 5 * K.J ≤ 3 * K.coreArithmeticDef_1504 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.core_arithmetic_le_lem_574 (i := 2) (j := 3) (by norm_num)) h_lt_hyp_600.le
    have h₃ := mul_le_mul_of_nonneg_right (hN.core_arithmetic_le_lem_574 (i := 2) (j := 5) (by norm_num)) h_lt_hyp_600.le
    have h₄ := mul_pos (hN.convex_measure_lt_lem_126 2) h_lt_hyp_600
    linarith
  linarith

end CoreArithmeticNs122

theorem core_arithmetic_eq_lem_11806 : IsCoreArithmeticEqPred2506 := by
  intro house core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_6054 val_fld_1808 val_fld_1136 val_fld_2398 val_fld_4656 val_fld_5810 val_fld_5406 A n ι
    _ _ K dep τ a hN shape V z l u G₀ g b s hz h_lin_indep_not_hyp core_arithmetic_eq_lem_15176 hu h_step_hyp_7302 h_step_hyp_18892 hG₁ hG₂ hs
  obtain ⟨b₀, h_step_hyp_29620, h_step_hyp_47570, h_step_hyp_50046⟩ := CoreArithmeticNs122.core_arithmetic_eq_lem_21376 h_lin_indep_not_hyp
  have finrank_le_lem_260 : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [h_step_hyp_29620]
    · have h_integrable_hyp_10 : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ≠ l := fun h => hβ (h_step_hyp_50046 β h)
      simp [hβ, h_integrable_hyp_10]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : WittSubspaceNs122 dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [finrank_le_lem_260 β]
    constructor
    · split_ifs <;> simp
    · simp
  have h_step_hyp_38296 : IsCoreArithmeticExistsPred358 s (0 : WittSubspaceNs122 dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [finrank_le_lem_260 b₀]; simp)⟩
  have mk := core_arithmetic_eq_lem_6156 K hN
  obtain ⟨-, hframe⟩ := val_fld_6054 K
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350
  obtain ⟨h_tendsto_hyp_20, h_step_hyp_16222, h_coeff_ne_zero_hyp_14, -, -⟩ := V.rep s 0 hwk
  have hloc : ∀ α, PlacedTensorLiouville.MatrixLinearNs370.Loc (a.F α) := a.val_fld_160.1
  have h_lt_hyp_742 := hN.core_arithmetic_le_lem_6550
  have h_lt_hyp_600 := hN.core_arithmetic_le_lem_4924
  have core_arithmetic_eq_lem_1694 : 2 ≤ K.k := by
    have h₁ := hN.nodes.1
    have h₂ := hN.core_arithmetic_le_lem_4868 (i := 0) (j := 122) (by norm_num)
    simp at h₂
    omega
  have h_lt_hyp_660 : 0 < K.k := by omega
  have h_le_hyp_14672 : (0 : ℝ) < K.k := by exact_mod_cast h_lt_hyp_660
  have h_exp_le_hyp_160 : (K.k : ℝ) ≤ Real.exp K.val_fld_6270 := hN.nodes.2.2.2.2.1
  have h_le_hyp_13540 : K.val_fld_6270 ≤ K.J / (K.Q : ℝ) ^ 12 := by
    have := div_le_div_of_nonneg_left h_lt_hyp_600.le (hN.core_arithmetic_le_lem_4584 12)
      (hN.core_arithmetic_le_lem_48 (i := 12) (j := 60) (by norm_num))
    linarith [hN.IsSchemesCurvesNeZeroPred10.2.1, hN.IsSchemesCurvesNeZeroPred10.2.2.1]
  have h_le_hyp_1992 : K.sig ≤ K.lam := by linarith [hN.core_arithmetic_le_lem_5902.2, hN.tendsto_eventually_lem_46]
  have h_eq_hyp_1564 := hN.combinatorics_graph_le_lem_2554
  have h_le_hyp_3070 : (G₀ : ℝ) ≤ K.Q * K.lam := hG₁.trans (mul_le_mul h_step_hyp_18892 h_le_hyp_1992 h_eq_hyp_1564.le h_lt_hyp_742.le)
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact core_arithmetic_eq_lem_15176 (zero_dvd_iff.1 hu)
  have huG : u ^ G₀ ≠ 0 := pow_ne_zero _ hu0
  have h_eq_hyp_5320 := witt_subspace_eq_of_mvpoly_poly_lem_350.len.le a.q (u ^ G₀)
  have h_step_hyp_2140 : ∀ X Y : A.M.Sub Unit,
      A.B.logPrimeSumDef_12 a.q (u ^ G₀) X Y ≤ G₀ * logNorm u * ConvexMeasureNs2062.rel X Y := by
    intro X Y
    rw [← h_step_hyp_7302]
    exact (h_eq_hyp_5320 X Y huG).2
  have h_step_hyp_11334 : ∀ z' : ι → K.C → ℤ, a.ConvexMeasureNs1540 z' → IsExpAbsLePred8 K a.q a.CombinatoricsGraphNs978 2 z' := fun z' h l' I =>
    (h l' I).trans (by gcongr; norm_num)
  have h_le_hyp_4448 : 0 ≤ logNorm u := (house u 0).1
  have h_mem_hyp_2086 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have h_eq_hyp_4680 : 3 * K.x ≤ a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ) := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    apply core_arithmetic_eq_lem_15176
    have h0 : z l = 0 := by
      funext I
      have h₁ := hz l I
      rw [← Real.exp_log (pow_pos h_mem_hyp_2086 (a.CombinatoricsGraphNs978 l)), Real.log_pow] at h₁
      exact hN.core_arithmetic_eq_zero_of_exp_abs_lem hlt (by norm_num) h₁
    rw [h0]
    exact CoreArithmeticNs122.artin_galois_eq_zero_lem_6 K
  have h_step_hyp_22862 : K.exp_eventually_lem_18 (a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ)) ∅ = K.J / (K.Q : ℝ) ^ 12 := by
    rw [CoreArithmeticNs104.exp_eventually_lem_18, if_pos h_eq_hyp_4680, CoreArithmeticNs104.IsTensorLiouvilleLtPred, if_pos rfl, sub_zero]
  let artinGaloisDef_98 : Fin K.k → ι → K.C → ℤ := fun v => z + Pi.single l (Pi.single ∅ ((v : ℤ) + 1))
  let IsPolynomialRingsExistsPred208 : Fin K.k → ℤ := fun v => (v : ℤ) + 1
  have val_fld_4070 : ∀ v, IsPolynomialRingsExistsPred208 v ≠ 0 := fun v => by simp only [IsPolynomialRingsExistsPred208]; omega
  by_cases coreArithmeticDef_2740 : ∃ v, -K.val (z l) = ((IsPolynomialRingsExistsPred208 v : ℤ) : A.CoreArithmeticNs16)
  ·
    obtain ⟨v, hv'⟩ := coreArithmeticDef_2740
    have h_mvpoly_poly_hyp_94 : K.val (z l) = ((-(IsPolynomialRingsExistsPred208 v) : ℤ) : A.CoreArithmeticNs16) := by rw [Int.cast_neg, ← hv', neg_neg]
    have h_step_hyp_47216 : logNorm u ≤ K.val_fld_6270 := by
      have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 core_arithmetic_eq_lem_15176 hu
      have h₂ := (house (K.val (z l)) 0).2.1
      have h₃ := (house (0 : A.CoreArithmeticNs16) 0).2.2.2.2.2.2.1 (-(IsPolynomialRingsExistsPred208 v)) K.val_fld_6270 (by linarith [hN.IsSchemesCurvesNeZeroPred10.1]) (by
        have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
        simp only [IsPolynomialRingsExistsPred208]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
      rw [h_mvpoly_poly_hyp_94] at h₁ h₂
      linarith
    exact CoreArithmeticNs122.core_arithmetic_le_lem_3424 hN (h_step_hyp_2140 _ _) (Nat.cast_nonneg G₀) h_le_hyp_3070 h_le_hyp_4448 h_step_hyp_47216
      (CoreArithmeticNs122.core_arithmetic_le_lem_5408 _ _)
  simp only [not_exists] at coreArithmeticDef_2740
  have witt_subspace_prop_lem_538 : ∀ v, IsExpAbsLePred8 K a.q a.CombinatoricsGraphNs978 2 (artinGaloisDef_98 v) := by
    intro v l' I
    have h₁ := hz l' I
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l' :=
      one_le_pow₀ (by exact_mod_cast a.q.2.one_lt.le)
    have he1 : Real.exp K.val_fld_6270 ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h_le_hyp_13540
    have hB : (0 : ℝ) ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := (Real.exp_pos _).le
    have hv1 : ((v : ℕ) : ℝ) + 1 ≤ K.k := by exact_mod_cast v.2
    have h_prod_hyp_2 : |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| ≤
        ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l' * Real.exp (K.exp_eventually_lem_18 (a.CombinatoricsGraphNs978 l' * Real.log ((a.q : ℕ) : ℝ)) I) := by
      by_cases hl' : l' = l
      · subst hl'
        by_cases hI : I = ∅
        · subst hI
          rw [h_step_hyp_22862]
          simp only [Pi.single_eq_same]
          push_cast
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hI, Int.cast_zero, abs_zero]
          positivity
      · rw [Pi.single_eq_of_ne hl', Pi.zero_apply, Int.cast_zero, abs_zero]
        positivity
    simp only [Nat.cast_one, one_mul] at h₁
    calc |((artinGaloisDef_98 v l' I : ℤ) : ℝ)| ≤ |((z l' I : ℤ) : ℝ)| +
          |((Pi.single l (Pi.single (∅ : K.C) ((v : ℤ) + 1)) : ι → K.C → ℤ) l' I : ℝ)| := by
          simp only [artinGaloisDef_98, Pi.add_apply]
          push_cast
          exact abs_add_le _ _
      _ ≤ 2 * (((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l' * Real.exp (K.exp_eventually_lem_18 (a.CombinatoricsGraphNs978 l' * Real.log ((a.q : ℕ) : ℝ)) I)) := by
        linarith
  have h_step_hyp_52628 : ∀ v, K.val (artinGaloisDef_98 v l) = K.val (z l) + ((IsPolynomialRingsExistsPred208 v : ℤ) : A.CoreArithmeticNs16) := by
    intro v
    simp only [artinGaloisDef_98, IsPolynomialRingsExistsPred208, Pi.add_apply, Pi.single_eq_same]
    rw [CoreArithmeticNs122.artin_galois_mem_lem_22, CoreArithmeticNs122.core_arithmetic_ne_lem_58]
  have analyticMatrixDef : ∀ v, MatrixLinearNs2764 (convexMeasureDef_90 (a.mv (artinGaloisDef_98 v)) a.F) (matrix_linear_exists_lem_20 (coreArithmeticDef_356 K dep (artinGaloisDef_98 v)) a.F) K.π ∧
      IsCoreArithmeticPropPred62 (coreArithmeticDef_356 K dep (artinGaloisDef_98 v)) (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))
        (coreArithmeticDef_198 (fun _ : Unit => ((b₀, false) : MatrixLinearNs1586 dep)) (fun _ => (b₀, true))
          (fun _ => ((IsPolynomialRingsExistsPred208 v : ℤ) : A.CoreArithmeticNs16)) (coreArithmeticDef_1100 K dep z)) := by
    intro v
    refine ⟨a.prop_fld_1470 _ (witt_subspace_prop_lem_538 v), ?_⟩
    have hp := (hframe dep (artinGaloisDef_98 v) 0).2.2.2.1
    rw [(hframe dep 0 0).1, zero_add] at hp
    rwa [CoreArithmeticNs122.core_arithmetic_eq_lem_21614 K h_step_hyp_29620 h_step_hyp_50046 z (artinGaloisDef_98 v) _ (fun l' hl' => by
      simp [artinGaloisDef_98, Pi.single_eq_of_ne hl']) (h_step_hyp_52628 v)]
  have artin_galois_eq_lem_4524 : IsConvexMeasureLePred8 (fun j : Fin n => G.wt dep s 0 (((b₀, false) : MatrixLinearNs1586 dep), j))
      (fun j : Fin n => G.wt dep s 0 (((b₀, true) : MatrixLinearNs1586 dep), j)) := by
    have ho : G.WittSubspaceNs122.coreArithmeticDef_96 b₀ < n := by rw [h_step_hyp_47570]; exact hN.core_arithmetic_le_lem_538
    have e₁ : (fun j : Fin n => G.wt dep s 0 (((b₀, false) : MatrixLinearNs1586 dep), j)) =
        IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 b₀) (0 + 1) := by
      funext j
      simp [G.wt, IsWittSubspaceLePred124, h_step_hyp_47570, finrank_le_lem_260]
    have e₀ : (fun j : Fin n => G.wt dep s 0 (((b₀, true) : MatrixLinearNs1586 dep), j)) =
        IsWittSubspaceLePred124 (G.WittSubspaceNs122.coreArithmeticDef_96 b₀) 0 := by
      funext j
      simp [G.wt, IsWittSubspaceLePred124, h_step_hyp_47570]
    rw [e₁, e₀, CoreArithmeticNs122.core_arithmetic_prop_lem_3356 ho, CoreArithmeticNs122.core_arithmetic_prop_lem_3356 ho]
    exact convex_measure_le_lem_3828 _ 0
  obtain ⟨C, hCD, h_step_hyp_46858⟩ := val_fld_1136 K hN a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (coreArithmeticDef_1100 K dep z) (b₀, false)
    (b₀, true) (G.wt dep s 0) (V.x s 0) IsPolynomialRingsExistsPred208 (fun v => a.mv (artinGaloisDef_98 v)) (fun v => coreArithmeticDef_356 K dep (artinGaloisDef_98 v))
    hloc (by simp) artin_galois_eq_lem_4524 (fun v w h => by simpa [IsPolynomialRingsExistsPred208, Fin.ext_iff] using h)
    (fun v => by
      have := v.2
      simp only [IsPolynomialRingsExistsPred208]
      rw [abs_of_nonneg (by positivity)]
      omega)
    h_tendsto_hyp_20 h_step_hyp_16222 (fun P => (hframe dep z z).2.2.2.2.1 P) analyticMatrixDef
  have h_step_hyp_2940 : logHeightFinrankDef_2 (0 : A.CoreArithmeticNs16) ≤ 3 * K.J := by
    have := (house (0 : A.CoreArithmeticNs16) 0).2.2.2.2.2.2.1 0 0 le_rfl (by simp)
    simp only [Int.cast_zero] at this
    linarith
  have h_step_hyp_5308 : ∀ v, (0 : A.CoreArithmeticNs16) ≠ ((IsPolynomialRingsExistsPred208 v : ℤ) : A.CoreArithmeticNs16) := fun v h => by
    have h' : ((IsPolynomialRingsExistsPred208 v : ℤ) : A.CoreArithmeticNs16) = 0 := h.symm
    exact val_fld_4070 v (by exact_mod_cast h')
  have h_log_hyp_70 : 0 ≤ Real.log ((a.q : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_step_hyp_29120 : logHeightFinrankDef_2 (K.val (z l)) ≤ 3 * K.J := by
    have hX : ∀ I, 0 ≤ a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 - K.IsTensorLiouvilleLtPred I :=
      fun I => by linarith [(hN.core_arithmetic_le_lem_6738 I).2, hN.IsSchemesCurvesNeZeroPred10.2.2.2.2.2, div_pos h_lt_hyp_600 (hN.core_arithmetic_le_lem_4584 12)]
    have hb := CoreArithmeticNs122.core_arithmetic_le_of_exp_abs_lem house K hN (z l) _ hX (fun I => by
      have h₁ := hz l I
      simp only [Nat.cast_one, one_mul] at h₁
      rw [CoreArithmeticNs104.exp_eventually_lem_18, if_pos h_eq_hyp_4680] at h₁
      rwa [add_sub_assoc, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos h_mem_hyp_2086 _)])
    have h₁ := (a.IsMatrixLinearLePred76 l).2
    have h₂ : K.J / K.Q ≤ K.J / 100 := div_le_div_of_nonneg_left h_lt_hyp_600.le (by norm_num) hN.core_arithmetic_le_lem_2252
    have h₃ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J / K.Q :=
      div_le_div_of_nonneg_left h_lt_hyp_600.le h_lt_hyp_742
        (by simpa using hN.core_arithmetic_le_lem_48 (i := 1) (j := 12) (by norm_num))
    have h₄ : (1 : ℝ) ≤ K.J / 100 := by
      rw [le_div_iff₀ (by norm_num)]
      have := hN.combinatorics_graph_le_lem_480
      have := hN.witt_subspace_le_of_submodule_lem_4 (i := 1) (j := 60) (by norm_num)
      nlinarith [hN.core_arithmetic_le_lem_2252]
    linarith
  have h_log_hyp_118 : logNorm u ≤ 3 * K.J := by
    have h₁ := (house u (K.val (z l))).2.2.2.2.2.1 core_arithmetic_eq_lem_15176 hu
    have h₂ := (house (K.val (z l)) 0).2.1
    linarith
  have h_eq_hyp_5246 := CoreArithmeticNs122.core_arithmetic_eq_lem_21614 K h_step_hyp_29620 h_step_hyp_50046 z z 0 (fun _ _ => rfl) (by rw [add_zero])
  have h_eq_hyp_3974 := CoreArithmeticNs122.core_arithmetic_eq_lem_21614 K h_step_hyp_29620 h_step_hyp_50046 z (Function.update z l 0) (-K.val (z l))
    (fun l' hl' => Function.update_of_ne hl' _ _) (by
      rw [Function.update_self, CoreArithmeticNs122.artin_galois_eq_zero_lem_6, add_neg_cancel])
  have hlhs : logHeightFinrankDef_2 (-K.val (z l)) ≤ 3 * K.J := by
    rw [(house (K.val (z l)) 0).2.2.2.2.1]
    exact h_step_hyp_29120
  have h_step_hyp_16062 := h_step_hyp_46858 0 h_step_hyp_2940 h_step_hyp_5308
  rw [h_eq_hyp_5246] at h_step_hyp_16062
  have h_eq_hyp_2608 := h_step_hyp_46858 (-K.val (z l)) hlhs coreArithmeticDef_2740
  rw [h_eq_hyp_3974] at h_eq_hyp_2608
  have h_diff_on_diff_eventually_hyp : ∀ β, s β ≤ (0 : WittSubspaceNs122 dep → ℝ≥0) β ∨
      Function.update z l 0 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) = (0 : ι → K.C → ℤ) (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) := by
    intro β
    by_cases hβ : G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β]
      simp [hβ]
  have h_step_hyp_14670 := val_fld_1808 K hN a.F (Function.update z l 0) 0 s 0 _ _ _ _ _ h_diff_on_diff_eventually_hyp h_eq_hyp_2608
  have rk := val_fld_5506 K hN a.F (coreArithmeticDef_1100 K dep z)
  have finrankSubmoduleSubmoduleDef_2 := val_fld_5506 K hN a.F (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep))
  have finrankSubmoduleDef_2 := val_fld_5506 K hN a.F (coreArithmeticDef_1100 K dep 0)
  have h_eq_hyp_6746 := (hframe dep (-z) z).2.2.2.1
  rw [add_neg_cancel, (hframe dep 0 0).1] at h_eq_hyp_6746
  have h_step_hyp_16948 := rk.back (coreArithmeticDef_356 K dep z) (coreArithmeticDef_356 K dep (-z)) (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) (a.mv z) _ _ _ 98 _ hloc
    (a.prop_fld_1470 z (h_step_hyp_11334 z hz)) ((hframe dep z z).2.2.1) h_eq_hyp_6746 h_step_hyp_16062
  have h_le_hyp_10024 : (K.k : ℝ) * (2 * K.coreArithmeticDef_1504 60) ≤ K.k * K.coreArithmeticDef_1504 50 := by
    have h₁ := hN.core_arithmetic_le_lem_574 (i := 50) (j := 60) (by norm_num)
    have h₂ := hN.convex_measure_lt_lem_126 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_14672.le
  have h_le_hyp_3844 : (K.k : ℝ) * (2 * K.coreArithmeticDef_1504 60) ≤ K.k * K.coreArithmeticDef_1504 52 := by
    have h₁ := hN.core_arithmetic_le_lem_574 (i := 52) (j := 60) (by norm_num)
    have h₂ := hN.convex_measure_lt_lem_126 60
    exact mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_14672.le
  have h_le_hyp_9270 : 2 ≤ K.Q ^ 10 := by
    have := hN.core_arithmetic_le_lem_4868 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hHL := val_fld_2398 a hN shape K.k s 0 ((a.mv z)⁻¹ • C.convex_measure_eq_lem_120 0) h_lt_hyp_660 hwk
    (finrankSubmoduleSubmoduleDef_2.mono _ _ _ _ _ _ _ _ h_step_hyp_16948 h_le_hyp_10024 (by norm_num) h_le_hyp_9270)
  rw [(mk.mv (a.mv z)⁻¹ (C.convex_measure_eq_lem_120 0) h_step_hyp_16062.1.1).1] at hHL
  have hce := hN.core_arithmetic_le_lem_2290
  obtain ⟨c, hc₁, hc₂, prop_fld_2202⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.level C a.q (-K.val (z l)) u G₀ (K.k * ⌈K.coreArithmeticDef_1504 4⌉₊)
    ((K.k : ℤ) * V.core_arithmetic_eq_of_matrix_lem_476 s 0 b - ((K.k * ⌈K.coreArithmeticDef_1504 4⌉₊ : ℕ) : ℤ)) core_arithmetic_eq_lem_1694 (neg_ne_zero.2 core_arithmetic_eq_lem_15176)
    (dvd_neg.2 hu) val_fld_4070 coreArithmeticDef_2740 (Nat.mul_pos h_lt_hyp_660 hce.2.2.1)
  have h_sum_hyp_326 : ∑ v, A.D (a.mv (artinGaloisDef_98 v) • V.x s 0) = K.k * A.D (V.x s 0) := hCD
  simp only [h_sum_hyp_326] at prop_fld_2202
  have h_lt_hyp_970 : (K.k : ℤ) * V.core_arithmetic_eq_of_matrix_lem_476 s 0 b - (K.k : ℤ) * (⌈K.coreArithmeticDef_1504 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have h_le_hyp_6228 : c ≤ (K.k : ℤ) * V.core_arithmetic_eq_of_matrix_lem_476 s 0 b := by
    push_cast at hc₂
    linarith
  have h_lt_hyp_2020 : (K.k : ℝ) * (V.core_arithmetic_eq_of_matrix_lem_476 s 0 b : ℝ) - (K.k : ℝ) * (⌈K.coreArithmeticDef_1504 4⌉₊ : ℝ) < c := by
    exact_mod_cast h_lt_hyp_970
  have h_le_hyp_12288 : (c : ℝ) ≤ (K.k : ℝ) * (V.core_arithmetic_eq_of_matrix_lem_476 s 0 b : ℝ) := by exact_mod_cast h_le_hyp_6228
  have h_step_hyp_44340 : -(⌈K.coreArithmeticDef_1504 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.core_arithmetic_eq_of_matrix_lem_476 s 0 b ∧
      (c : ℝ) / K.k - V.core_arithmetic_eq_of_matrix_lem_476 s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.core_arithmetic_eq_of_matrix_lem_476 s 0 b = ((c : ℝ) - K.k * V.core_arithmetic_eq_of_matrix_lem_476 s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ h_le_hyp_14672]
      linarith
    · rw [div_le_iff₀ h_le_hyp_14672]
      linarith
  have h_abs_hyp_32 : |(c : ℝ) / K.k - V.core_arithmetic_eq_of_matrix_lem_476 s 0 b| ≤ 2 * K.coreArithmeticDef_1504 4 := by
    rw [abs_le]
    constructor <;> linarith [h_step_hyp_44340.1, h_step_hyp_44340.2, hce.2.1]
  have hw₁ := V.coreArithmeticDef_804 s 0 b
  have hw₂ := V.coreArithmeticDef_804 s 0 (b - g)
  have h_eq_hyp_2946 : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - G₀ * K.k := by
    push_cast
    ring
  have h_abs_hyp_168 : |(((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.core_arithmetic_eq_of_matrix_lem_476 s 0 (b - g)| ≤
      5 * K.coreArithmeticDef_1504 4 := by
    have e : (((c - (G₀ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - G₀ := by
      rw [h_eq_hyp_2946]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    have h4 := hN.core_arithmetic_le_lem_5704 (i := 4) (by norm_num)
    constructor <;> linarith [h_step_hyp_44340.1, h_step_hyp_44340.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hce.2.1]
  have ts₁ := val_fld_4656 a hN shape K.k 2 z s 0 (C.convex_measure_eq_lem_120 0) c (V.core_arithmetic_eq_of_matrix_lem_476 s 0 b) (2 * K.coreArithmeticDef_1504 4) h_lt_hyp_660 h_step_hyp_38296
    (rk.mono _ _ _ _ _ _ _ _ h_step_hyp_16062 h_le_hyp_3844 (by norm_num) le_rfl) h_abs_hyp_32
  have ts₂ := val_fld_4656 a hN shape K.k 2 0 s 0 (C.convex_measure_eq_lem_120 (-K.val (z l))) (c - (G₀ : ℤ) * (K.k : ℤ))
    (V.core_arithmetic_eq_of_matrix_lem_476 s 0 (b - g)) (5 * K.coreArithmeticDef_1504 4) h_lt_hyp_660 h_step_hyp_38296
    (finrankSubmoduleDef_2.mono _ _ _ _ _ _ _ _ h_step_hyp_14670 h_le_hyp_3844 (by norm_num) le_rfl) h_abs_hyp_168
  rw [h_eq_hyp_2946] at ts₂
  have h_step_hyp_52470 : a.ConvexMeasureNs1540 0 := fun l' I => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have h_eq_hyp_6614 := ((val_fld_5406 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, h_step_hyp_38296⟩).1
  have h_eq_hyp_3878 := ((val_fld_5406 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨h_step_hyp_52470, h_step_hyp_38296⟩).1
  have h_step_hyp_62746 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.core_arithmetic_le_lem_4868 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  have dA := (val_fld_5810 a hN shape).2 _ _ _ _ _ _ _ h_eq_hyp_6614 ts₁ h_step_hyp_62746.1
  have h_le_hyp_2858 := (val_fld_5810 a hN shape).2 _ _ _ _ _ _ _ ts₂ h_eq_hyp_3878 h_step_hyp_62746.2
  have hmid := CoreArithmeticNs122.core_arithmetic_le_lem_6668 hN (by exact_mod_cast h_lt_hyp_660) (h_eq_hyp_5320 _ _ huG).1
    (by push_cast; exact mul_le_mul_of_nonneg_left hce.1 h_le_hyp_14672.le) prop_fld_2202 hHL h_coeff_ne_zero_hyp_14
    hN.nodes.2.2.2.2.2.1
  have h_le_hyp_9042 : (G₀ : ℝ) * logNorm u ≤ K.Q * K.lam * (3 * K.J) :=
    mul_le_mul h_le_hyp_3070 h_log_hyp_118 h_le_hyp_4448 (mul_nonneg h_lt_hyp_742.le hN.tendsto_eventually_lem_46.le)
  have hd₁ := ConvexMeasureNs2062.tendsto_le_lem_20 (V.val ⟨z, s, 0, b⟩) ((C.convex_measure_eq_lem_120 0).step c)
  have hd₂ := ConvexMeasureNs2062.tendsto_le_lem_20 ((C.convex_measure_eq_lem_120 (-K.val (z l))).step ((c : ℝ) - G₀ * K.k))
    (V.val ⟨0, s, 0, b - g⟩)
  exact CoreArithmeticNs122.core_arithmetic_prop_lem_2602 hN (witt_subspace_eq_of_mvpoly_poly_lem_350.len.det_eq_lem_342 _ _ _ _ _ huG) (witt_subspace_eq_of_mvpoly_poly_lem_350.len.det_eq_lem_342 _ _ _ _ _ huG)
    (h_step_hyp_2140 _ _) (h_step_hyp_2140 _ _) hmid h_le_hyp_9042 (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) hd₁ hd₂
    dA h_le_hyp_2858

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
