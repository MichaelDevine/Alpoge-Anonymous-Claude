module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGalois196
public import Proofs.CombinatoricsGraph.ArtinGaloisNs66CombinatoricsGraphCard
public import Proofs.ArtinGalois.ArtinGaloisNs66WittSubspaceEq
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart8
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart10
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart7
public import Proofs.ArtinGalois.ArtinGaloisNs66MatrixLinearLe
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1044ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart5

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
theorem artin_galois_le_lem_2430 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] (N : ℕ) [NeZero N]
    (AlgebraicNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ArtinGaloisStruct10 w.toExt)
    (p : CoreArithmeticNs226 L) (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p) (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S),
    tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef (Q.us Q.D.c₀)) ≤ tensorLiouvilleDef_126 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100 + K * Q.MvpolyPolyStruct30 ^ K * (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨10 ^ 6, by norm_num, ?_⟩
  intro w sc g c σ₀ core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 h_step_hyp_47426 h_step_hyp_44734 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 core_arithmetic_le_lem_5848 N core_arithmetic_le_lem_5370 AlgebraicNumbers core_arithmetic_le_lem_5186 C core_arithmetic_le_lem_2266 core_arithmetic_le_lem_6098 cp p S Q
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨Q.D.c₀⟩
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have h_le_hyp_2972 : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := Q.D.exp_eventually_lem_18
    exact (one_le_pow₀ val_fld_5822).trans h3
  have val_fld_588 : 1 ≤ Q.MvpolyPolyStruct30 := Q.prop_fld_1400
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact inv_pos.2 val_fld_2864
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ val_fld_5822
  have h_step_hyp_16180 : x * sc.T = 1 := by rw [hx]; exact inv_mul_cancel₀ val_fld_2864.ne'
  have h_norm_lt_hyp_2 : ∀ k : ℕ, sc.T ^ (-(k : ℤ)) = x ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, hx, inv_pow]
  have hZT : Q.MvpolyPolyStruct30 ≤ sc.T ^ 2 := by
    have h1 := Q.prop_fld_2062
    have h2 : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [Real.rpow_two] at h2
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = ((p.1.P : ℕ) : ℝ) ^ Q.b' := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ hP1
  have h_step_hyp_56554 : 1 ≤ A' := by rw [hA']; exact one_le_pow₀ hP1
  have h_card_le_hyp_46 : A ≤ Q.MvpolyPolyStruct30 ^ 3 := by rw [hA]; exact Q.pow_le.1
  have h_le_hyp_268 : A' ≤ Q.MvpolyPolyStruct30 ^ 3 := by rw [hA']; exact Q.pow_le.2
  have h_step_hyp_61688 : ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) = A := by rw [hA]; push_cast; ring
  have h_step_hyp_11444 : ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) = A' := by rw [hA']; push_cast; ring
  have hnpos : 0 < (p.1.P : ℕ) ^ Q.b := pow_pos p.1.P.2.pos _
  have h_lt_hyp_656 : 0 < (p.1.P : ℕ) ^ Q.b' := pow_pos p.1.P.2.pos _
  have hcoe : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, h_step_hyp_61688]
  have h_step_hyp_24708 : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A' := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, h_step_hyp_11444]
  have h_step_hyp_57170 : ∀ s z, ConvexMeasureNs1422.convex_measure_le_lem_46 s (((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) • z) Q.artinGaloisDef_196 =
      ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) * ConvexMeasureNs1422.convex_measure_le_lem_46 ((primePrimeDef_4 p.1.P).up Q.b s) z Q.D.polynomialRingsDef_44 := fun s z => by
    rw [(Q.matrix_linear_eq_lem_13182 s z).1]; push_cast; ring
  have h_step_hyp_55888 : ∀ s z, ConvexMeasureNs1422.convex_measure_le_lem_46 s (((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) • z) Q.IsArtinGaloisExistsPred100 =
      ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) * ConvexMeasureNs1422.convex_measure_le_lem_46 ((primePrimeDef_4 p.1.P).up Q.b' s) z Q.E.polynomialRingsDef_44 := fun s z => by
    rw [(Q.matrix_linear_eq_lem_13182 s z).2]; push_cast; ring
  have h_le_hyp_12514 := Q.D.convex_measure_le_lem_1784
  have h_prod_le_hyp_10 := Q.D.lo_le
  have h_le_hyp_1440 := Q.D.sum_le_lem_802
  have h_eq_hyp_8224 := Q.E.convex_measure_le_lem_1784
  have h_le_hyp_8260 := Q.E.lo_le
  have h_eq_hyp_6986 := Q.E.sum_le_lem_802
  obtain ⟨h_step_hyp_17034, h_step_hyp_44530⟩ : ∃ r : ℝ, r = max (A * Q.D.hi) (A' * Q.E.hi) := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_21616, h_step_hyp_23544⟩ : ∃ r : ℝ, r = min (A * Q.D.lo) (A' * Q.E.lo) := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_27350, h_step_hyp_35318⟩ : ∃ r : ℝ, r = g.β * min A A' := ⟨_, rfl⟩
  have h_eq_hyp_8824 : 1 ≤ min A A' := le_min hA1 h_step_hyp_56554
  have h_step_hyp_3436 : min A A' ≤ A := min_le_left _ _
  have h_le_hyp_11950 : min A A' ≤ A' := min_le_right _ _
  have h_le_hyp_2996 : A * Q.D.hi ≤ h_step_hyp_17034 := h_step_hyp_44530 ▸ le_max_left _ _
  have h_le_hyp_2306 : A' * Q.E.hi ≤ h_step_hyp_17034 := h_step_hyp_44530 ▸ le_max_right _ _
  have h_le_hyp_5344 : h_step_hyp_21616 ≤ A * Q.D.lo := h_step_hyp_23544 ▸ min_le_left _ _
  have h_le_hyp_3086 : h_step_hyp_21616 ≤ A' * Q.E.lo := h_step_hyp_23544 ▸ min_le_right _ _
  have h_le_hyp_1210 : g.β * A ≤ A * Q.D.lo := by
    rw [mul_comm A]; exact mul_le_mul_of_nonneg_right h_le_hyp_12514 (by linarith)
  have h_le_hyp_624 : g.β * A' ≤ A' * Q.E.lo := by
    rw [mul_comm A']; exact mul_le_mul_of_nonneg_right h_eq_hyp_8224 (by linarith)
  have h_le_hyp_7166 : g.β ≤ h_step_hyp_21616 := by
    rw [h_step_hyp_23544]
    exact le_min ((le_mul_of_one_le_right h_ne_zero_hyp_1696.le hA1).trans h_le_hyp_1210)
      ((le_mul_of_one_le_right h_ne_zero_hyp_1696.le h_step_hyp_56554).trans h_le_hyp_624)
  have h_le_hyp_4948 : g.β ≤ h_step_hyp_27350 := by rw [h_step_hyp_35318]; exact le_mul_of_one_le_right h_ne_zero_hyp_1696.le h_eq_hyp_8824
  have h_le_hyp_4392 : h_step_hyp_27350 ≤ h_step_hyp_21616 := by
    rw [h_step_hyp_35318, h_step_hyp_23544]
    exact le_min ((mul_le_mul_of_nonneg_left h_step_hyp_3436 h_ne_zero_hyp_1696.le).trans h_le_hyp_1210)
      ((mul_le_mul_of_nonneg_left h_le_hyp_11950 h_ne_zero_hyp_1696.le).trans h_le_hyp_624)
  have h_le_hyp_4886 : h_step_hyp_27350 ≤ g.β * A := by rw [h_step_hyp_35318]; exact mul_le_mul_of_nonneg_left h_step_hyp_3436 h_ne_zero_hyp_1696.le
  have h_le_hyp_3018 : h_step_hyp_27350 ≤ g.β * A' := by rw [h_step_hyp_35318]; exact mul_le_mul_of_nonneg_left h_le_hyp_11950 h_ne_zero_hyp_1696.le
  have h_le_hyp_15386 : h_step_hyp_17034 ≤ g.β * Q.MvpolyPolyStruct30 := by
    rw [h_step_hyp_44530, hA, hA']
    exact max_le Q.val_fld_5628.1 Q.val_fld_5628.2
  have h_le_hyp_9258 : h_step_hyp_17034 ≤ g.β * sc.T ^ 2 := h_le_hyp_15386.trans (mul_le_mul_of_nonneg_left hZT h_ne_zero_hyp_1696.le)
  have h_mem_hyp_874 : h_step_hyp_17034 ≤ Fintype.card C / 2 * h_step_hyp_21616 := by
    rw [h_step_hyp_44530, h_step_hyp_23544, hA, hA']
    exact Q.wide
  have h_lt_hyp_1870 : 0 < h_step_hyp_21616 := by linarith
  have h_lt_hyp_1806 : 0 < h_step_hyp_17034 := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) h_le_hyp_2996
  have h_lt_hyp_2140 : 0 < h_step_hyp_27350 := by linarith
  obtain ⟨HI, h_eq_hyp_3018⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_step_hyp_17034 := ⟨h_step_hyp_17034.toNNReal, Real.coe_toNNReal _ h_lt_hyp_1806.le⟩
  obtain ⟨IsFinrankExistsPred28, h_step_hyp_3018⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_step_hyp_21616 := ⟨h_step_hyp_21616.toNNReal, Real.coe_toNNReal _ h_lt_hyp_1870.le⟩
  obtain ⟨a₀, h_eq_hyp_2286⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_step_hyp_27350 := ⟨h_step_hyp_27350.toNNReal, Real.coe_toNNReal _ h_lt_hyp_2140.le⟩
  obtain ⟨δ, h_step_hyp_60002⟩ : ∃ t : ℝ≥0, (t : ℝ) = x ^ 2 := ⟨(x ^ 2).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  obtain ⟨MatrixLinearNs996, val_fld_4070⟩ : ∃ r : ℝ, r = norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨IsArtinGaloisEqPred1428, h_le_hyp_6554⟩ : ∃ r : ℝ, r = norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.us Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  have h_le_hyp_11042 : MatrixLinearNs996 ≤ Q.MvpolyPolyStruct30 := val_fld_4070 ▸ Q.abs_le_lem_2132.1
  have h_le_hyp_9460 : IsArtinGaloisEqPred1428 ≤ Q.MvpolyPolyStruct30 := h_le_hyp_6554 ▸ Q.abs_le_lem_2132.2.1
  have h_le_hyp_15142 : 0 ≤ norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) := dist_nonneg
  have h_le_hyp_14736 : 0 ≤ norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.us Q.D.c₀)) := dist_nonneg
  have hnx : norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) ≤ Q.MvpolyPolyStruct30 := ArtinGaloisNs2952.submodule_matrix_abs_le_lem h_le_hyp_15142 Q.abs_le_lem_2132.1 val_fld_588
  have h_eq_hyp_2426 : norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.us Q.D.c₀)) ≤ Q.MvpolyPolyStruct30 := ArtinGaloisNs2952.submodule_matrix_abs_le_lem h_le_hyp_14736 Q.abs_le_lem_2132.2.1 val_fld_588
  obtain ⟨o, ho⟩ : ∃ r : ℝ, r = h_step_hyp_27350 * (Q.MvpolyPolyStruct30 + 1) * x ^ 8 + 20 * Q.MvpolyPolyStruct30 ^ 3 * g.β * x ^ 20 := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ r : ℝ, r = (Q.MvpolyPolyStruct30 + 1) * x ^ 8 := ⟨_, rfl⟩
  have h_step_hyp_48892 : Q.D.o = 20 * g.β * x ^ 20 := by
    unfold ArtinGaloisNs750.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_norm_lt_hyp_2]
  have h_step_hyp_57148 : Q.E.o = 20 * g.β * x ^ 20 := by
    unfold ArtinGaloisNs750.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_norm_lt_hyp_2]
  have h_eq_hyp_7790 : sc.T ^ (-8 : ℤ) = x ^ 8 := by rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, h_norm_lt_hyp_2]
  have h_le_hyp_14548 : 1 ≤ Q.MvpolyPolyStruct30 ^ 3 := one_le_pow₀ val_fld_588
  have h_le_hyp_3280 : 0 ≤ x ^ 20 := by positivity
  have h_le_hyp_6580 : 0 ≤ x ^ 8 := by positivity
  have h_ne_zero_hyp_1678 : 0 ≤ Q.D.o := by rw [h_step_hyp_48892]; positivity
  have h_le_hyp_4572 : 0 ≤ Q.E.o := by rw [h_step_hyp_57148]; positivity
  have h_step_hyp_7762 : A * Q.D.o ≤ o := by
    rw [h_step_hyp_48892, ho]
    have h1 : A * (20 * g.β * x ^ 20) ≤ Q.MvpolyPolyStruct30 ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right h_card_le_hyp_46 (by positivity)
    have h2 : 0 ≤ h_step_hyp_27350 * (Q.MvpolyPolyStruct30 + 1) * x ^ 8 := by positivity
    linarith
  have h_le_hyp_13378 : A' * Q.E.o ≤ o := by
    rw [h_step_hyp_57148, ho]
    have h1 : A' * (20 * g.β * x ^ 20) ≤ Q.MvpolyPolyStruct30 ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right h_le_hyp_268 (by positivity)
    have h2 : 0 ≤ h_step_hyp_27350 * (Q.MvpolyPolyStruct30 + 1) * x ^ 8 := by positivity
    linarith
  have h_le_hyp_14478 : Q.D.o ≤ o := le_trans (le_mul_of_one_le_left h_ne_zero_hyp_1678 hA1) h_step_hyp_7762
  have h_step_hyp_33364 : Q.E.o ≤ o := le_trans (le_mul_of_one_le_left h_le_hyp_4572 h_step_hyp_56554) h_le_hyp_13378
  have h_le_hyp_1724 : 0 ≤ o := le_trans h_ne_zero_hyp_1678 h_le_hyp_14478
  have h_le_hyp_12368 : 0 ≤ o₁ := by rw [ho₁]; positivity
  have hh : ∀ v, Real.log (1 + NumberField.house (Q.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    ArtinGaloisNs2952.log_le_lem_688 h_le_hyp_13692 (NumberField.house_nonneg _) (Q.D.inf_place_exp_le_lem_6 v)
  have h_ne_hyp_50 : ∀ v v', Q.E.MatrixLinearNs2022.τ • Q.D.ul v ≠ (Q.E.cur.cN v' : 𝓞 L) := by
    intro v v'
    have := Q.E.off v v'
    rwa [Q.val_fld_4746] at this
  have h_step_hyp_14060 : ∀ v, Q.E.zmodDef_102 v = Q.D.zmodDef_102 v := fun v => by
    unfold ArtinGaloisNs750.zmodDef_102
    rw [Q.X_eq, Q.val_fld_4746, Q.witt_subspace_eq_lem_2884]
  have h_step_hyp_52928 : ∀ v, Q.E.CoreArithmeticNs2796 (fun o => (Q.E.zmodDef_102 v o, Q.E.MatrixLinearNs2022.T₀ o)) =
      Q.D.CoreArithmeticNs2796 (fun o => (Q.D.zmodDef_102 v o, Q.D.MatrixLinearNs2022.T₀ o)) := fun v => by
    show S.CoreArithmeticNs2796 _ = S.CoreArithmeticNs2796 _
    rw [h_step_hyp_14060, Q.val_fld_5640]
  have h_step_hyp_46402 : Q.E.CoreArithmeticNs2796 Q.E.Y = Q.D.CoreArithmeticNs2796 Q.D.Y := by
    show S.CoreArithmeticNs2796 _ = S.CoreArithmeticNs2796 _
    rw [Q.witt_subspace_eq_lem_2884]
  obtain ⟨B, hB, h_eq_hyp_3362, prod_prop_lem⟩ := ArtinGaloisNs1044.artin_galois_eq_lem_1420 Q.D
  have hB' : B.Is fun o => (Q.E.MatrixLinearNs2022.X o, Q.E.MatrixLinearNs2022.T₀ o, Q.E.Y o) := by
    rw [Q.X_eq, Q.val_fld_5640, Q.witt_subspace_eq_lem_2884]; exact hB
  choose schemesCurvesDef_666 artin_galois_eq_lem_4258 using Q.artin_galois_eq_lem_9952
  have hinj : Function.Injective fun v => ((schemesCurvesDef_666 v : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    intro a a' h
    have h1 : Q.D.IsConvexMeasureExistsPred2 a = Q.D.IsConvexMeasureExistsPred2 a' := by rw [← (artin_galois_eq_lem_4258 a).1, ← (artin_galois_eq_lem_4258 a').1]; exact congrArg _ h
    exact Q.D.inj (OnePoint.coe_injective h1)
  obtain ⟨matrixLinearDef_936, hleft⟩ : ∃ matrixLinearDef_936 : OnePoint (PrimeZmodPrimeStruct p.1.P) → C,
      ∀ v, matrixLinearDef_936 ((schemesCurvesDef_666 v : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) = v :=
    ⟨Function.invFun _, Function.leftInverse_invFun hinj⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (OnePoint (PrimeZmodPrimeStruct p.1.P)),
      V = Finset.univ.image fun v => ((schemesCurvesDef_666 v : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := ⟨_, rfl⟩
  have h_eq_hyp_6144 : (OnePoint.infty : OnePoint (PrimeZmodPrimeStruct p.1.P)) ∉ V := by
    rw [hV]; simp
  have hcard : V.card = Fintype.card C := by
    rw [hV, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have h_card_le_hyp_296 : (HI : ℝ) ≤ V.card * IsFinrankExistsPred28 / 2 := by
    rw [h_eq_hyp_3018, h_step_hyp_3018, hcard]; linarith
  obtain ⟨Fs, h_step_hyp_35182⟩ : ∃ Fs : OnePoint (PrimeZmodPrimeStruct p.1.P) → S.R.F,
      Fs = fun z => Q.D.CoreArithmeticNs2796 (fun o => (Q.D.zmodDef_102 (matrixLinearDef_936 z) o, Q.D.MatrixLinearNs2022.T₀ o)) := ⟨_, rfl⟩
  obtain ⟨Φ, h_step_hyp_55298⟩ : ∃ Φ : OnePoint (PrimeZmodPrimeStruct p.1.P) → S.R.F, Φ = fun z => S.zmodZmodDef (Q.xs (matrixLinearDef_936 z)) := ⟨_, rfl⟩
  obtain ⟨sumDef_606, h_step_hyp_54736⟩ : ∃ sumDef_606 : OnePoint (PrimeZmodPrimeStruct p.1.P) → S.R.F, sumDef_606 = fun z => S.zmodZmodDef (Q.us (matrixLinearDef_936 z)) := ⟨_, rfl⟩
  have hFs : ∀ z ∈ V, Q.D.CoreArithmeticNs2796 Q.D.Y ⊞₂ Fs z = S.zmodZmodDef (B.top w.W) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_hyp_35182, hleft]
    exact prod_prop_lem v
  have hΦ : ∀ z ∈ V, norm_integral_eq_of_measurable_lem (Φ z) ^ 2 = MatrixLinearNs996 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_hyp_55298, hleft, val_fld_4070, Q.artin_galois_eq_lem_6740 v]
  have hu : ∀ z ∈ V, norm_integral_eq_of_measurable_lem (sumDef_606 z) ^ 2 = IsArtinGaloisEqPred1428 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_hyp_54736, hleft, h_le_hyp_6554, Q.artin_galois_eq_lem_10364 v]
  have he : ∀ z ∈ V, tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef (Q.us Q.D.c₀)) ≤ tensorLiouvilleDef_126 (Φ z) (sumDef_606 z) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_hyp_55298, h_step_hyp_54736, hleft]
    exact le_of_eq (Q.integral_eq_lem_164 v).symm
  have h_step_hyp_17156 : norm_integral_eq_of_measurable_lem Q.artinGaloisDef_196 ^ 2 ≤ MatrixLinearNs996 + o₁ := by
    obtain ⟨V₀, h_step_hyp_53970, hpr, matrix_linear_mem_lem_1702⟩ := Q.prop_fld_620 Q.D.c₀
    have h := Q.D.artin_galois_le_of_log_lem_2 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) (hh Q.D.c₀) V₀ h_step_hyp_53970 hpr _ matrix_linear_mem_lem_1702
    rw [(Q.artin_galois_eq_lem_8462 (S.zmodZmodDef (Q.xs Q.D.c₀))).1, val_fld_4070, ho₁]
    rw [h_eq_hyp_7790] at h
    have h2 : (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.MvpolyPolyStruct30 + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_6580
    linarith
  have h_step_hyp_27326 : norm_integral_eq_of_measurable_lem Q.IsArtinGaloisExistsPred100 ^ 2 ≤ IsArtinGaloisEqPred1428 + o₁ := by
    obtain ⟨V₀, h_step_hyp_53970, hpr, matrix_linear_mem_lem_1702⟩ := Q.prop_fld_1694 Q.D.c₀
    have h := Q.E.artin_galois_le_of_log_lem_2 (Q.D.ul Q.D.c₀) (h_ne_hyp_50 Q.D.c₀) (hh Q.D.c₀) V₀ h_step_hyp_53970 hpr _ matrix_linear_mem_lem_1702
    rw [(Q.artin_galois_eq_lem_8462 (S.zmodZmodDef (Q.us Q.D.c₀))).2.1, h_le_hyp_6554, ho₁]
    rw [h_eq_hyp_7790] at h
    have h2 : (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.MvpolyPolyStruct30 + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_6580
    linarith
  have h_le_hyp_9140 : (HI : ℝ) * Q.D.sumDef_106 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (HI • Q.D.CoreArithmeticNs2796 Q.D.Y) Q.artinGaloisDef_196 - Q.artinGaloisDef_196.matrix_linear_le_lem_12 := by
    have ht := hcoe HI
    rw [h_eq_hyp_3018] at ht
    have h_le_hyp_12624 : 1 ≤ Q.D.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) h_le_hyp_12624).trans h_le_hyp_2996
    have h2 : Q.D.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact h_le_hyp_9258.trans (le_mul_of_one_le_right (by positivity) hA1)
    have hc := Q.D.artin_galois_le_lem_3584 _ h1 h2 h3
    have hl := ArtinGaloisNs2952.artin_galois_le_lem_3258 _ hnpos _ h_step_hyp_57170 (s := OnePoint.infty) (AnalyticZeroFree.Field.PolynomialRingsNs2332.core_arithmetic_eq_lem_17656 (p.1.P : ℕ) Q.b)
      (Q.D.CoreArithmeticNs2796 Q.D.Y) HI Q.D.sumDef_106 (Q.D.o - Q.D.polynomialRingsDef_44.matrix_linear_le_lem_12) (by linarith)
    rw [h_step_hyp_61688] at hl
    have matrix_linear_eq_lem_5466 : Q.artinGaloisDef_196.matrix_linear_le_lem_12 = A * Q.D.polynomialRingsDef_44.matrix_linear_le_lem_12 := by rw [hA]; exact Q.core_arithmetic_ne_zero_lem_58.1
    rw [matrix_linear_eq_lem_5466]
    linarith
  have h_le_hyp_4070 : (HI : ℝ) * Q.E.sumDef_106 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (HI • Q.D.CoreArithmeticNs2796 Q.D.Y) Q.IsArtinGaloisExistsPred100 - Q.IsArtinGaloisExistsPred100.matrix_linear_le_lem_12 := by
    have ht := h_step_hyp_24708 HI
    rw [h_eq_hyp_3018] at ht
    have h_le_hyp_10424 : 1 ≤ Q.E.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) h_le_hyp_10424).trans h_le_hyp_2306
    have h2 : Q.E.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact h_le_hyp_9258.trans (le_mul_of_one_le_right (by positivity) h_step_hyp_56554)
    have hc := Q.E.artin_galois_le_lem_3584 _ h1 h2 h3
    rw [h_step_hyp_46402] at hc
    have hl := ArtinGaloisNs2952.artin_galois_le_lem_3258 _ h_lt_hyp_656 _ h_step_hyp_55888 (s := OnePoint.infty) (AnalyticZeroFree.Field.PolynomialRingsNs2332.core_arithmetic_eq_lem_17656 (p.1.P : ℕ) Q.b')
      (Q.D.CoreArithmeticNs2796 Q.D.Y) HI Q.E.sumDef_106 (Q.E.o - Q.E.polynomialRingsDef_44.matrix_linear_le_lem_12) (by linarith)
    rw [h_step_hyp_11444] at hl
    have matrix_linear_eq_lem_5466 : Q.IsArtinGaloisExistsPred100.matrix_linear_le_lem_12 = A' * Q.E.polynomialRingsDef_44.matrix_linear_le_lem_12 := by rw [hA']; exact Q.core_arithmetic_ne_zero_lem_58.2
    rw [matrix_linear_eq_lem_5466]
    linarith
  have h_mem_hyp_4274 : ∀ z ∈ V, (IsFinrankExistsPred28 : ℝ) * Q.D.mvpolyPolyProdDef_8 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 z (IsFinrankExistsPred28 • Fs z) Q.artinGaloisDef_196 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_hyp_35182, hleft]
    have ht := hcoe IsFinrankExistsPred28
    rw [h_step_hyp_3018] at ht
    have h1 : ((IsFinrankExistsPred28 / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.D.artin_galois_le_lem_948 v _ h1
    have hl := ArtinGaloisNs2952.artin_galois_le_lem_3258 _ hnpos _ h_step_hyp_57170 (artin_galois_eq_lem_4258 v).1 _ IsFinrankExistsPred28 Q.D.mvpolyPolyProdDef_8 Q.D.o hc
    rw [h_step_hyp_61688] at hl
    linarith
  have h_mem_hyp_4382 : ∀ z ∈ V, (IsFinrankExistsPred28 : ℝ) * Q.E.mvpolyPolyProdDef_8 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 z (IsFinrankExistsPred28 • Fs z) Q.IsArtinGaloisExistsPred100 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_hyp_35182, hleft]
    have ht := h_step_hyp_24708 IsFinrankExistsPred28
    rw [h_step_hyp_3018] at ht
    have h1 : ((IsFinrankExistsPred28 / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.artin_galois_le_lem_948 v _ h1
    rw [h_step_hyp_52928 v] at hc
    have hl := ArtinGaloisNs2952.artin_galois_le_lem_3258 _ h_lt_hyp_656 _ h_step_hyp_55888 (artin_galois_eq_lem_4258 v).2 _ IsFinrankExistsPred28 Q.E.mvpolyPolyProdDef_8 Q.E.o hc
    rw [h_step_hyp_11444] at hl
    linarith
  have h_mem_hyp_3754 : ∀ z ∈ V, ((δ * a₀ : ℝ≥0) : ℝ) * MatrixLinearNs996 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 z ((δ * a₀) • Φ z) Q.artinGaloisDef_196 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_hyp_55298, hleft]
    obtain ⟨V₀, h_step_hyp_53970, hpr, matrix_linear_mem_lem_1702⟩ := Q.prop_fld_620 v
    have ht := hcoe (δ * a₀)
    have core_arithmetic_prop_lem_2528 : ((δ * a₀ : ℝ≥0) : ℝ) = x ^ 2 * h_step_hyp_27350 := by rw [NNReal.coe_mul, h_step_hyp_60002, h_eq_hyp_2286]
    rw [core_arithmetic_prop_lem_2528] at ht
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
    have h1 : ((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.MatrixLinearNs2022.MatrixLinearNs298 := by
      rw [ht, Q.val_fld_2194, div_le_iff₀ (by linarith)]
      exact (mul_le_of_le_one_left h_lt_hyp_2140.le hx2).trans h_le_hyp_4886
    have hc := Q.D.artin_galois_prop_of_log_lem_12 (Q.D.ul v) (Q.D.off v) (hh v) v rfl V₀ h_step_hyp_53970 hpr (Q.xs v) matrix_linear_mem_lem_1702 _ h1
    rw [Q.artin_galois_eq_lem_6740 v, h_eq_hyp_7790, ← val_fld_4070] at hc
    have hl := ArtinGaloisNs2952.artin_galois_le_lem_3258 _ hnpos _ h_step_hyp_57170 (artin_galois_eq_lem_4258 v).1 _ (δ * a₀) MatrixLinearNs996
      (((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [h_step_hyp_61688, ht, core_arithmetic_prop_lem_2528] at hl
    rw [core_arithmetic_prop_lem_2528]
    have hE : A * (x ^ 2 * h_step_hyp_27350 / A * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * x ^ 8) =
        x ^ 2 * h_step_hyp_27350 * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : x ^ 2 * h_step_hyp_27350 * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ h_step_hyp_27350 * (Q.MvpolyPolyStruct30 + 1) * x ^ 8 := by
      have h5 : x ^ 2 * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) + 1) ≤ Q.MvpolyPolyStruct30 + 1 :=
        (mul_le_of_le_one_left (by linarith) hx2).trans (by linarith)
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h5 (mul_nonneg h_lt_hyp_2140.le h_le_hyp_6580)
      linarith
    have ho' : h_step_hyp_27350 * (Q.MvpolyPolyStruct30 + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.MvpolyPolyStruct30 ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have h_mem_hyp_884 : ∀ z ∈ V, (a₀ : ℝ) * IsArtinGaloisEqPred1428 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 z (a₀ • sumDef_606 z) Q.IsArtinGaloisExistsPred100 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_step_hyp_54736, hleft]
    obtain ⟨V₀, h_step_hyp_53970, hpr, matrix_linear_mem_lem_1702⟩ := Q.prop_fld_1694 v
    have ht := h_step_hyp_24708 a₀
    rw [h_eq_hyp_2286] at ht
    have h1 : ((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.MatrixLinearNs2022.MatrixLinearNs298 := by
      rw [ht, Q.val_fld_1142, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.artin_galois_prop_of_log_lem_12 (Q.D.ul v) (h_ne_hyp_50 v) (hh v) v (by rw [Q.val_fld_4746]) V₀ h_step_hyp_53970 hpr (Q.us v) matrix_linear_mem_lem_1702 _ h1
    rw [Q.artin_galois_eq_lem_10364 v, h_eq_hyp_7790, ← h_le_hyp_6554] at hc
    have hl := ArtinGaloisNs2952.artin_galois_le_lem_3258 _ h_lt_hyp_656 _ h_step_hyp_55888 (artin_galois_eq_lem_4258 v).2 _ a₀ IsArtinGaloisEqPred1428
      (((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.us Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [h_step_hyp_11444, ht] at hl
    have hE : A' * (h_step_hyp_27350 / A' * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.us Q.D.c₀)) + 1) * x ^ 8) =
        h_step_hyp_27350 * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.us Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : h_step_hyp_27350 * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ h_step_hyp_27350 * (Q.MvpolyPolyStruct30 + 1) * x ^ 8 := by
      have h5 : norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.us Q.D.c₀)) + 1 ≤ Q.MvpolyPolyStruct30 + 1 := by linarith
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h5 (mul_nonneg h_lt_hyp_2140.le h_le_hyp_6580)
      linarith
    have ho' : h_step_hyp_27350 * (Q.MvpolyPolyStruct30 + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.MvpolyPolyStruct30 ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have h_step_hyp_22952 : ∀ m : ℝ, 0 ≤ m → h_step_hyp_17034 * (m / (g.β * sc.T ^ 2)) ≤ m := fun m hm => by
    rw [← mul_div_assoc]
    exact div_le_of_le_mul₀ (by positivity) hm (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_le_hyp_9258 hm)
  have h_step_hyp_47998 : -(HI : ℝ) * (Q.D.mvpolyPolyProdDef_8 + Q.D.sumDef_106) - o ≤
      (HI : ℝ) * tensorLiouvilleDef_126 Q.artinGaloisDef_196 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) (S.zmodZmodDef (B.mvpoly_poly_eq_lem_14 w.W))) := by
    have hneg := Q.D.artin_galois_le_lem_2224 B hB
    rw [← (Q.artin_galois_eq_lem_8462 (S.zmodZmodDef (B.mvpoly_poly_eq_lem_14 w.W))).2.2.1] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg h_lt_hyp_1806.le
    have h2 := h_step_hyp_22952 _ h_ne_zero_hyp_1678
    rw [h_eq_hyp_3018]
    linarith
  have h_step_hyp_49250 : -(HI : ℝ) * (Q.E.mvpolyPolyProdDef_8 + Q.E.sumDef_106) - o ≤
      (HI : ℝ) * tensorLiouvilleDef_126 Q.IsArtinGaloisExistsPred100 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) (S.zmodZmodDef (B.mvpoly_poly_eq_lem_14 w.W))) := by
    have hneg := Q.E.artin_galois_le_lem_2224 B hB'
    rw [← (Q.artin_galois_eq_lem_8462 (S.zmodZmodDef (B.mvpoly_poly_eq_lem_14 w.W))).2.2.2] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg h_lt_hyp_1806.le
    have h2 := h_step_hyp_22952 _ h_le_hyp_4572
    rw [h_eq_hyp_3018]
    linarith
  have h_lt_hyp_232 : 0 < IsFinrankExistsPred28 := by rw [← NNReal.coe_pos, h_step_hyp_3018]; exact h_lt_hyp_1870
  have h_lt_hyp_786 : 0 < HI := by rw [← NNReal.coe_pos, h_eq_hyp_3018]; exact h_lt_hyp_1806
  have h_lt_hyp_178 : 0 < δ := by rw [← NNReal.coe_pos, h_step_hyp_60002]; positivity
  have hδ1 : δ ≤ 1 := by rw [← NNReal.coe_le_coe, h_step_hyp_60002, NNReal.coe_one]; exact pow_le_one₀ hx0.le hx1
  have h_lt_hyp_1770 : 0 < a₀ := by rw [← NNReal.coe_pos, h_eq_hyp_2286]; exact h_lt_hyp_2140
  have h_le_hyp_13768 : a₀ ≤ IsFinrankExistsPred28 := by rw [← NNReal.coe_le_coe, h_eq_hyp_2286, h_step_hyp_3018]; exact h_le_hyp_4392
  have key := combinatorics_graph_prop_of_card_lem_20 (K := PrimeZmodPrimeStruct p.1.P) (M := S.R) (p.1.P : ℕ) V h_eq_hyp_6144 hq IsFinrankExistsPred28 HI δ a₀ h_lt_hyp_232 h_lt_hyp_786 h_card_le_hyp_296
    h_lt_hyp_178 hδ1 h_lt_hyp_1770 h_le_hyp_13768 h_le_hyp_1724 h_le_hyp_12368 h_eq_hyp_3362 Fs Φ sumDef_606 hFs Q.D.mvpolyPolyProdDef_8 Q.D.sumDef_106 Q.E.mvpolyPolyProdDef_8 Q.E.sumDef_106 MatrixLinearNs996 IsArtinGaloisEqPred1428
    (tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef (Q.us Q.D.c₀))) hΦ hu he Q.artin_galois_eq_lem_942.1 Q.artin_galois_eq_lem_942.2 h_step_hyp_17156 h_step_hyp_27326
    h_le_hyp_9140 h_le_hyp_4070 h_mem_hyp_4274 h_mem_hyp_4382 h_mem_hyp_3754 h_mem_hyp_884 h_step_hyp_47998 h_step_hyp_49250
  rw [h_step_hyp_60002, h_eq_hyp_2286] at key
  rw [ho, ho₁] at key
  rw [← hx]
  have hfin := ArtinGaloisNs2952.polynomial_rings_eq_lem_56 hx0 hx1 val_fld_588 (by rw [val_fld_4070]; positivity) (by rw [h_le_hyp_6554]; positivity) h_le_hyp_11042 h_le_hyp_9460 h_ne_zero_hyp_1696
    h_le_hyp_4948 Q.prop_fld_2312
  refine le_trans key ?_
  rw [add_assoc, add_assoc]
  exact add_le_add (le_of_eq rfl) (by linarith [hfin])

end ArtinDedekindLSeries.ArtinGaloisNs66
