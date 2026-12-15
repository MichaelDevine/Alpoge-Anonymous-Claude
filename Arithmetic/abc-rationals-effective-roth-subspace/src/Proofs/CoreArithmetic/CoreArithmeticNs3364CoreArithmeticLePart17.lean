import Proofs.CombinatoricsGraph.CoreArithmeticNs3364WeightsAbsLe1072Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3364PartialAbsSum24
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart16
import Proofs.CoreArithmetic.CoreArithmeticNs2618CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem core_arithmetic_le_lem_3816 (q : Nat.Primes) (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).nu_2 ((m : ℝ≥0) • y)) ((A.pl q).nu_2 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).abs_eq_zero_lem_218 _ _).1.trans ?_
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (FilteredRingGrading.abs_le_lem_1176 (A.pl q).convex_measure_eq_lem_1214 y y') (Nat.cast_nonneg m)

private theorem core_arithmetic_le_lem_4984 (q : Nat.Primes) (g : SchemesCurvesNs400) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).nu_2 ((m : ℝ≥0) • y)) ((A.pl q).nu_2 ((m : ℝ≥0) • y)) ≤
      m * dist (g • y) y := by
  rw [← (A.convex_measure_eq_lem_3856 q g _ y ((A.pl q).nu_2 y)).1, A.toConvexMeasureNs210.convex_measure_eq_lem_4068]
  exact core_arithmetic_le_lem_3816 q m (g • y) y

private theorem log_le_lem_602 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have diff_on_diff_exists_lem_8 : Real.log (2 * R) ≤ 2 * R :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := by gcongr
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
private theorem core_arithmetic_le_lem_3668 (h : K.CombinatoricsGraphNs1010) : 1 + 1 ≤ K.Q ^ 59 := by
  have := h.core_arithmetic_le_lem_5590 (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega

namespace CoreArithmeticNs1506
variable {R : CoreArithmeticLawsNs4 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem core_arithmetic_prop_lem_474 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (hg : CoreArithmeticNs1506 R q m) :
    R.IsPrimePrimeEqPred2 q m := by
  have hloc : ∀ α, Loc (R.Z α) := R.val_fld_160.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have sumDef_588 := (K.core_arithmetic_prop_of_card_lem_42 h (Z' := R.Z) 1 R.val_fld_160 (fun α => (core_arithmetic_le_lem_182 h α).2)
    (card_le_lem_654 h hs).1).2.1
  have hc := core_arithmetic_le_lem_3668 h
  have hy := (CombinatoricsGraphNs514.CoreArithmeticNs3568.abs_le_lem_2208 h sumDef_588 R.val_fld_4074 R.detDef_6.2 (by norm_num) (by norm_num)
    hc).1
  have hd : dist ((A.pl q).nu_2 ((m : ℝ≥0) • R.yp)) (R.submodule_eq_lem_8 q m) ≤
      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152 + (K.mvpolyPolyFinrankDef 60 + K.mvpolyPolyFinrankDef 60 + 1)) := by
    refine (core_arithmetic_le_lem_3816 q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, combinatorics_graph_le_lem_742 h hs]
  have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [h.core_arithmetic_eq_lem_23080 K.π (a := 15) (i := 5) (j := 20) rfl]
    have := h.core_arithmetic_le_lem_3370 (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.normDef_24.1.le (by norm_num) (by linarith)
  have e1 : (K.Q : ℝ) ^ 15 * (m * K.mvpolyPolyFinrankDef 59) = m * K.mvpolyPolyFinrankDef 44 := by
    rw [mul_left_comm, h.core_arithmetic_eq_lem_7064 (a := 15) (i := 44) rfl]
  have h_le_hyp_5894 := h.core_arithmetic_le_lem_3370 (i := 0) (j := 2) (by norm_num)
  have h_le_hyp_5664 := h.core_arithmetic_le_lem_1632 (i := 0) (j := 44) (by norm_num)
  have h_le_hyp_4054 := h.core_arithmetic_le_lem_1632 (i := 0) (j := 60) (by norm_num)
  rw [K.core_arithmetic_eq_lem_9314] at h_le_hyp_5664 h_le_hyp_4054
  have hunit : K.mvpolyPolyFinrankDef 44 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152 + (K.mvpolyPolyFinrankDef 60 + K.mvpolyPolyFinrankDef 60 + 1)) ≤
      2 * (K.Q : ℝ) ^ 2 * K.coreArithmeticDef_152 := by
    nlinarith [h.core_arithmetic_le_lem_2964]
  refine ((core_arithmetic_prop_of_prime_lem_72 h hs hloc (div_nonneg h.normDef_24.1.le (h.core_arithmetic_le_lem_914 20).le)
    (mul_nonneg hm (h.core_arithmetic_le_lem_6698 59).le) hg.step).core_arithmetic_prop_lem_1400 (R.submodule_eq_lem_8 q m)).mono hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]

theorem core_arithmetic_le_lem_5602 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ)
    (hg : CoreArithmeticNs1506 R q m) (g : SchemesCurvesNs400) (hoff : IsConvexMeasureExistsPred96 (convexMeasureDef_894 g (R.Z ∘ Sum.inl)) (R.Z ∘
        Sum.inl) K.π) :
    dist (g • R.submodule_eq_lem_8 q m) (R.submodule_eq_lem_8 q m) ≤ m * (3 * K.mvpolyPolyFinrankDef 60) := by
  have h_step_hyp_41566 : IsConvexMeasureLePred44 (R.Z ∘ Sum.inl) (absDef_426 K dep ∘ Sum.inl) 0 :=
    core_arithmetic_eq_lem_20226.1 R.Z (absDef_426 K dep) 0 R.val_fld_160 ⟨Sum.inl, Sum.inl_injective⟩
  have sumDef_588 := (K.core_arithmetic_prop_of_card_lem_42 h (Z' := R.Z ∘ Sum.inl) 1 h_step_hyp_41566 (fun α => (core_arithmetic_le_lem_182 h _).2)
    (card_le_lem_654 h hs).2.1).2.1
  have hc := core_arithmetic_le_lem_3668 h
  have h_cont_hyp_126 := (R.val_fld_2600.smul h g fun α => R.val_fld_160.1 (Sum.inl α)).matrix_linear_eq_lem_8810 h (i := 99) hoff
  have hy := (CombinatoricsGraphNs514.CoreArithmeticNs3568.abs_le_lem_2208 h sumDef_588 h_cont_hyp_126 R.val_fld_2600 (by norm_num) (by norm_num) hc)
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.mvpolyPolyFinrankDef 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.core_arithmetic_le_lem_5662 (i := 60) le_rfl]
  exact (core_arithmetic_le_lem_4984 q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

theorem core_arithmetic_prop_lem_2662 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (hg : CoreArithmeticNs1506 R q m) :
    IsLogLePred62 K q (R.submodule_eq_lem_8 q m) := by
  have sumDef_588 := (K.core_arithmetic_prop_of_card_lem_42 h (Z' := R.Z) 1 R.val_fld_160 (fun α => (core_arithmetic_le_lem_182 h α).2)
    (card_le_lem_654 h hs).1).2.1
  have hc := core_arithmetic_le_lem_3668 h
  have hy := (CombinatoricsGraphNs514.CoreArithmeticNs3568.abs_le_lem_2208 h sumDef_588 R.val_fld_4074 R.val_fld_4074 (by norm_num) (by norm_num)
    hc).2.2.1
  have hN : 0 ≤ norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254 := by
    rw [← Place.abs_eq_zero_lem_38 (A.pl q)]
    exact dist_nonneg
  have hlu : m * Real.log (q : ℕ) ≤ K.coreArithmeticDef_2540 := by linarith [hg.hi, h.abelian_heights_le_lem_248.1]
  have h_le_hyp_2322 : K.mvpolyPolyFinrankDef 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 / 2 * K.J := by
    have h1 := h.core_arithmetic_le_lem_1632 (i := 0) (j := 73) (by norm_num)
    have h2 := h.core_arithmetic_le_lem_3370 (i := 0) (j := 8) (by norm_num)
    rw [K.core_arithmetic_eq_lem_9314, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.core_arithmetic_le_lem_2562]) h.core_arithmetic_le_lem_4924.le
  unfold IsLogLePred62 CoreArithmeticLawsNs4.submodule_eq_lem_8
  rw [Place.abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254) = (m * Real.log (q : ℕ)) * norm_integral_eq_of_measurable_lem R.y₀.matrix_linear_eq_lem_3254 := by ring
    _ ≤ K.coreArithmeticDef_2540 * (CoreArithmeticNs3958.coreArithmeticDef_1642 K.level (absDef_320 K dep τ) 0 + K.mvpolyPolyFinrankDef                                60) :=
        by
        gcongr
        · exact h.core_arithmetic_lt_lem_26.le
        · linarith [(abs_le.1 hy).2]
    _ = K.coreArithmeticDef_2540 * CoreArithmeticNs3958.coreArithmeticDef_1642 K.level (absDef_320 K dep τ) 0 + K.mvpolyPolyFinrankDef                                 73 *
        K.J := by
        rw [mul_add, K.core_arithmetic_eq_lem_19818]
    _ ≤ (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J := by
        linarith [combinatorics_graph_le_lem_1258 h hs]

theorem MatrixLinearNs108 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (hg : CoreArithmeticNs1506 R q m) :
    CoreArithmeticNs60.CoreArithmeticNs910 K.level R.I (fun y => -CoreArithmeticNs2618.logPrimePrimeDef d q (R.submodule_eq_lem_8 q m) y)
      ((K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J) (K.mvpolyPolyFinrankDef 60 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
  have hvol : (A.pl q).convex_measure_eq_lem_7024 (R.submodule_eq_lem_8 q m) = 0 := ((A.pl q).abs_eq_zero_lem_218 _ 0).2.1
  refine ⟨fun y z hy hz => ?_, fun g y hg' hy => ?_, fun y hy => ?_⟩
  · have := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.abs_eq_zero_lem_246 A d q (R.submodule_eq_lem_8 q m) hvol).2 K.level.schemesCurvesDef_788 y z
      K.level.core_arithmetic_le_lem_1038 K.level.finrank_lt_lem_104.box
      K.level.prop_fld_876 hy.1 hz.1 hy.2.1 hz.2.1
    have := log_le_lem_602 K.level.finrank_lt_lem_104.nonneg K.level.prop_fld_876
    linarith [h.matrix_linear_le_lem_536]
  · obtain ⟨I', hdisj, h_eq_hyp_9790⟩ := hg'
    have h_witt_le_hyp : IsConvexMeasureExistsPred96 (convexMeasureDef_894 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [show convexMeasureDef_894 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
        funext fun x => MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 hdisj.symm (R.prop_fld_648 x)]
      exact (show IsConvexMeasureExistsPred96 (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by simp [IsConvexMeasureExistsPred96, MatrixLinearNs370.card_abs_prod_le_lem]).trans
        h.normDef_24.1.le
    have hd := hg.core_arithmetic_le_lem_5602 h hs g h_witt_le_hyp
    have e1 := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.core_arithmetic_eq_lem_2864 A d q g (g⁻¹ • R.submodule_eq_lem_8 q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.lipschitz A d q (g⁻¹ • R.submodule_eq_lem_8 q m) (R.submodule_eq_lem_8 q m)
      ((A.witt_subspace_eq_lem_2598 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.submodule_eq_lem_8 q m) (R.submodule_eq_lem_8 q m) =
        dist (g • R.submodule_eq_lem_8 q m) (R.submodule_eq_lem_8 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hn : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := dist_nonneg
    have prop_fld_212 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have := h.core_arithmetic_le_lem_3370 (i := 0) (j := 13) (by norm_num)
      have := h.core_arithmetic_le_lem_3482
      nlinarith [hg.hi, h.abelian_heights_le_lem_248.1, h.core_arithmetic_lt_lem_26]
    have core_arithmetic_exists_lem_630 : Real.log ((q : ℕ) : ℝ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g⁻¹ • R.submodule_eq_lem_8 q m) (R.submodule_eq_lem_8 q m))
        ≤ K.mvpolyPolyFinrankDef 60 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist (g • R.submodule_eq_lem_8 q m) (R.submodule_eq_lem_8 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (m * (3 * K.mvpolyPolyFinrankDef 60))) := by gcongr
        _ = K.mvpolyPolyFinrankDef 60 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.mvpolyPolyFinrankDef 60 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * K.J := by
          gcongr
          exact mul_nonneg (h.core_arithmetic_le_lem_6698 60).le hn
        _ = K.mvpolyPolyFinrankDef 60 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by ring
    change -CoreArithmeticNs2618.logPrimePrimeDef d q (R.submodule_eq_lem_8 q m) y - K.mvpolyPolyFinrankDef 60 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤
      -CoreArithmeticNs2618.logPrimePrimeDef d q (R.submodule_eq_lem_8 q m) (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y)
    rw [e1]
    linarith [(abs_le.1 e2).2]
  · calc -CoreArithmeticNs2618.logPrimePrimeDef d q (R.submodule_eq_lem_8 q m) y
        ≤ Real.log ((q : ℕ) : ℝ) * dist (R.submodule_eq_lem_8 q m) Chain2.o * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
          (CoreArithmeticNs2618.core_arithmetic_eq_lem_21036.lipschitz A d q _ _ hvol hvol).2.2.2.1 y hy.1
      _ ≤ (K.Q : ℝ) ^ 8 * K.coreArithmeticDef_152 * K.J * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
          mul_le_mul_of_nonneg_right (hg.core_arithmetic_prop_lem_2662 h hs) dist_nonneg

end CoreArithmeticNs1506

end ExplicitBounds.CoreArithmeticNs3364
