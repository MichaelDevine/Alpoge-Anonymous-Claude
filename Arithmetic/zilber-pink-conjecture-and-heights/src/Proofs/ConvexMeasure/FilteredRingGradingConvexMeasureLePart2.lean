module

public import Proofs.ConvexMeasure.HeightsMatrixLinearNs1734Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L] {T K : L} {x : FilteredRingGrading L} {c : ℝ}

theorem convex_measure_le_lem_2190 (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    tensorLiouvilleDef_126 (propIndicator T) x - tensorLiouvilleDef_126 (propIndicator K) x ≤ c * (val T - val K) := by
  haveI := Fact.mk h
  rw [← integral_le_lem_54 K T x, ← show mass_2 (Set.Icc K T) = val T - val K from CoreArithmeticExtendNs4.convex_measure_eq_lem_496 ⊤,
      ← card_sum_eq_lem_40]
  refine convex_measure_le_lem_610 (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [convex_measure_lt_lem_302 ha]
    exact le_top
  · rw [convex_measure_le_lem_886 ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = K from sup_eq_right.2
      ((inf_comm _ _).trans_le ((inf_le_inf_left T (x.anti ha.le)).trans hc)))).le
theorem convex_measure_le_lem_3450 (h : K ≤ T) (hc : T ≤ x.step c) :
    c * (val T - val K) ≤ tensorLiouvilleDef_126 (propIndicator T) x - tensorLiouvilleDef_126 (propIndicator K) x := by
  haveI := Fact.mk h
  rw [← integral_le_lem_54 K T x, ← show mass_2 (Set.Icc K T) = val T - val K from CoreArithmeticExtendNs4.convex_measure_eq_lem_496 ⊤,
      ← card_sum_eq_lem_40]
  refine convex_measure_le_lem_610 (fun a => ?_ : ∀ a, _ ≤ _)
  rcases le_or_gt a c with ha | ha
  · rw [convex_measure_lt_lem_302 ha]
    exact (Subtype.ext (show x.step a ⊓ T ⊔ K = T by
      rw [inf_eq_right.2 (hc.trans (x.anti ha)), sup_eq_left.2 h])).ge
  · rw [convex_measure_le_lem_886 ha]
    exact bot_le
private theorem convex_measure_le_lem_1358 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (propIndicator T).step a ⊓ (propIndicator K).step b ≤ (propIndicator (T ⊔ K)).step a ⊓ (propIndicator (T ⊓ K)).step b := by
  simp only [convex_measure_le_lem_1502]
  split_ifs <;> first
    | (simp; done)
    | linarith
    | exact le_inf (inf_le_left.trans le_sup_left) le_rfl
theorem abs_eq_lem_1098 (T K : L) : propIndicator T ⊞₂ propIndicator K = propIndicator (T ⊔ K) ⊞₂ propIndicator (T ⊓ K) := by
  refine convex_measure_eq_lem_494 (fun a b => ?_) (by simp only [convex_measure_eq_lem_1062, convex_measure_eq_lem_3758, ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30,
      le_refl])
  rcases le_total b a with hab | hab
  · exact (convex_measure_le_lem_1358 T K hab).trans (convex_measure_le_lem_2472 _ _ a b)
  · simpa only [inf_comm, sup_comm, add_comm] using
      (convex_measure_le_lem_1358 K T hab).trans (convex_measure_le_lem_2472 _ _ b a)
theorem convex_measure_le_lem_2156 (x y : FilteredRingGrading L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  convex_measure_le_lem_2472 x y a b
end PlacedTensorLiouville.FilteredRingGrading

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}

theorem convex_measure_eq_lem_462 : PlacedTensorLiouville.mass_2 S.ConvexMeasureStruct42 = 1 :=
  tendsto_nhds_unique S.IrredStruct2.tendsto_eq_lem_452 (tendsto_const_nhds.congr fun _ => S.A.mass.symm)
private theorem convex_measure_eq_lem_954 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.matrix_linear_eq_lem_11786 y i) (S.matrix_linear_eq_lem_11786 y' i) = CoreArithmeticNs3666.tensorLiouvilleDef_126 (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [matrix_linear_eq_lem_11786, matrix_linear_eq_lem_11786, CoreArithmeticNs3666.convex_measure_le_lem_1476, NNReal.coe_inv, NNReal.coe_natCast]
  ring
private theorem convex_measure_eq_lem_1884 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.matrix_linear_eq_lem_11786 y i).step a = (y i).step (a * S.lam i) := by
  rw [matrix_linear_eq_lem_11786, FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero (by exact_mod_cast (by linarith : (0 : ℝ) < S.lam i).ne')),
    NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
private theorem CoreArithmeticNs42.tensor_liouville_eq_lem_620 (h : S.CoreArithmeticNs42 y x.1) : FilteredRingGrading.TensorLiouvilleNs82 R.U (S.matrix_linear_eq_lem_11786 y) := by
  refine FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_4 fun ε hε => ?_
  obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, y', h', hb⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.matrix_linear_eq_lem_11786 y', FilteredRingGrading.TensorLiouvilleNs82.convex_measure_prop_lem_4 (a + 1) ?_, ?_⟩
  · filter_upwards [hb, CoreArithmeticNs1618.convex_measure_eventually_lem_86 S] with i hi hl
    refine FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 ((hi.computable_exists_lem_38.smul ((S.lam i : ℝ≥0)⁻¹)).mono ?_)
    have := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
    rw [NNReal.coe_inv, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
      inv_mul_le_iff₀ (by linarith)]
    nlinarith
  · filter_upwards [(h.tendsto_eq_lem_554 h').eventually_lt_const hd] with i hi
    rw [matrix_linear_eq_lem_11786, matrix_linear_eq_lem_11786, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
    linarith
theorem CoreArithmeticNs42.convex_measure_eq_lem_3210 (h : S.CoreArithmeticNs42 y x.1) :
    FilteredRingGrading.TensorLiouvilleNs82 R.U (S.matrix_linear_eq_lem_11786 y) ∧ S.IrredStruct2.convexMeasureDef_2 (S.matrix_linear_eq_lem_11786 y) = S.IsCoreArithmeticEqPred10 x := by
  refine ⟨CoreArithmeticNs42.tensor_liouville_eq_lem_620 h, ?_⟩
  have hr := S.prime_eq_lem_232 x
  rw [IsCoreArithmeticEqPred10, ← dist_eq_zero]
  refine tendsto_nhds_unique (S.IrredStruct2.tendsto_eq_lem_554 (CoreArithmeticNs42.tensor_liouville_eq_lem_620 h) (CoreArithmeticNs42.tensor_liouville_eq_lem_620 hr)) ?_
  simpa only [matrix_linear_eq_lem_11786, matrix_linear_eq_lem_11786, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div,
      dist_self] using h.tendsto_eq_lem_554 hr
theorem convex_measure_eq_lem_4810 : ConvexMeasureNs964 S.IsCoreArithmeticEqPred10 :=
  ⟨fun x z => show _ = CoreArithmeticNs3666.tensorLiouvilleDef_126 x.1 z.1 from tendsto_nhds_unique
    (S.IrredStruct2.tendsto_eq_lem_540 (CoreArithmeticNs42.tensor_liouville_eq_lem_620 (S.prime_eq_lem_232 x)) (CoreArithmeticNs42.tensor_liouville_eq_lem_620 (S.prime_eq_lem_232 z)))
    (by simpa only [convex_measure_eq_lem_954] using (S.prime_eq_lem_232 x).tendsto_eq_lem_540 (S.prime_eq_lem_232 z))⟩
theorem convex_measure_eq_zero_lem_260 (x : S.X) : (S.IsCoreArithmeticEqPred10 x).integrable_integral_eq_of_tendsto_lem = 0 :=
  tendsto_nhds_unique (S.IrredStruct2.tendsto_eventually_lem_26 (CoreArithmeticNs42.tensor_liouville_eq_lem_620 (S.prime_eq_lem_232 x))) (by
    simpa only [matrix_linear_eq_lem_11786, FilteredRingGrading.integral_le_lem_12, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div] using
      (S.prime_eq_lem_232 x).1.mean.tendsto_div_nhds_zero)
theorem inj_eq_lem_342 : Function.Injective S.IsCoreArithmeticEqPred10 :=
  fun x z e => dist_eq_zero.1 (by rw [← (convex_measure_eq_lem_4810 (S := S)).convex_measure_eq_zero_lem_24 x z, e, dist_self])
private theorem mono_eventually_lem_4 (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.IsSubmoduleIffPred T ≤ S.IsSubmoduleIffPred T' := by
  have e : S.IsSubmoduleIffPred T = S.IsSubmoduleIffPred (T ⊓ T') := S.IrredStruct2.core_arithmetic_eq_lem_25524 (h.mono fun i hi => (inf_eq_left.2
      hi).symm)
  rw [e, S.convex_measure_eq_lem_2728]
  exact inf_le_right
theorem CoreArithmeticNs42.convex_measure_le_lem_1098 (h : S.CoreArithmeticNs42 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.IsSubmoduleIffPred (fun i => (y i).step (b i)) ≤ (S.IsCoreArithmeticEqPred10 x).step β := by
  rw [← (CoreArithmeticNs42.convex_measure_eq_lem_3210 h).2, S.IrredStruct2.tensor_liouville_mem_lem_18 (CoreArithmeticNs42.convex_measure_eq_lem_3210 h).1]
  refine le_iInf₂ fun c hc => mono_eventually_lem_4 ?_
  filter_upwards [hb.eventually (lt_mem_nhds (hc.trans_le le)),
    CoreArithmeticNs1618.convex_measure_eventually_lem_86 S] with i hi hl
  rw [convex_measure_eq_lem_1884 y hl]
  exact (y i).anti ((lt_div_iff₀ (by linarith)).1 hi).le
theorem CoreArithmeticNs42.convex_measure_le_of_tendsto_lem_34 (h : S.CoreArithmeticNs42 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.IsCoreArithmeticEqPred10 x).step β ≤ S.IsSubmoduleIffPred fun i => (y i).step (b i) := by
  obtain ⟨c, h₁, h₂⟩ := exists_between lt
  rw [← (CoreArithmeticNs42.convex_measure_eq_lem_3210 h).2, S.IrredStruct2.tensor_liouville_mem_lem_18 (CoreArithmeticNs42.convex_measure_eq_lem_3210 h).1]
  refine (iInf₂_le c h₂).trans (mono_eventually_lem_4 ?_)
  filter_upwards [hb.eventually (gt_mem_nhds h₁), CoreArithmeticNs1618.convex_measure_eventually_lem_86 S] with i hi hl
  rw [convex_measure_eq_lem_1884 y hl]
  exact (y i).anti ((div_lt_iff₀ (by linarith)).1 hi).le
private theorem WittSubspaceNs282.convex_measure_eventually_lem_30 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 4, ?_⟩
  filter_upwards [hC, hC', CoreArithmeticNs1618.convex_measure_eventually_lem_86 S, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i h₁ h₂
      h₃ h₄
  have sup := S.d.matrix_card_le_lem_2 (h.word i) (h'.word i)
  have : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  norm_num at sup
  nlinarith
theorem WittSubspaceNs282.abs_eq_lem_14 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : S.WittSubspaceNs282 (T ⊔ T') :=
  let ⟨C, hC⟩ := WittSubspaceNs282.convex_measure_eventually_lem_30 h h'
  ⟨fun i => (h.word i).sup (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ ((h.word i).inf (h'.word i))))⟩
theorem WittSubspaceNs282.convex_measure_prop_lem_8 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : S.WittSubspaceNs282 (T ⊓ T') :=
  let ⟨C, hC⟩ := WittSubspaceNs282.convex_measure_eventually_lem_30 h h'
  ⟨fun i => (h.word i).inf (h'.word i), C, hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ ((h.word i).sup (h'.word i))))⟩
private theorem WittSubspaceNs282.abs_eventually_lem_4 (h : S.WittSubspaceNs282 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  let ⟨C, hC⟩ := h.deg
  ⟨C, hC.mono fun i hi => abs_le.2 ⟨hi, by linarith [S.d.nonpos _ (h.word i)]⟩⟩
theorem WittSubspaceNs282.tendsto_eq_lem_156 (h : S.WittSubspaceNs282 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.matrix_linear_le_lem_12 T)) := by
  obtain ⟨C, hC⟩ := WittSubspaceNs282.abs_eventually_lem_4 h
  refine tendsto_eq_lem_214 R.U (C := C) ?_
  filter_upwards [hC, CoreArithmeticNs1618.convex_measure_eventually_lem_86 S, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i h₁ h₂ h₃
  rw [abs_div, abs_of_pos (show (0 : ℝ) < S.lam i * R.J i by nlinarith), div_le_iff₀ (by nlinarith)]
  exact h₁
private theorem convex_measure_iff_lem_88 (U : S.A.M.Sub Unit) : ConvexMeasureNs2026.ConvexMeasureNs836 (FilteredRingGrading.propIndicator U) 1 := by
  refine ⟨fun a => ?_, FilteredRingGrading.convex_measure_le_lem_3596 U (by simp), FilteredRingGrading.convex_measure_eq_lem_5914 U (by simp)⟩
  have e : ∀ z : ℤ, ((⌈a⌉ : ℤ) : ℝ) ≤ z ↔ a ≤ z := fun z => by exact_mod_cast Int.ceil_le
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, ← Int.cast_zero (R := ℝ), ← Int.cast_one (R := ℝ), e]
private theorem abelian_heights_mem_lem_42 (T : S.MatrixLinearNs1734) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) :=
  ⟨by exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A]
      exact CoreArithmeticExtendNs4.convex_measure_le_lem_156 _))⟩
theorem convex_measure_eq_lem_1978 (T : S.MatrixLinearNs1734) (i : ℕ) : ConvexMeasureNs2026.ConvexMeasureNs836 (S.convexMeasureDef_852 T i) (S.lam i) := by
  rcases Nat.eq_zero_or_pos (S.lam i) with h0 | hpos
  · simpa [convexMeasureDef_852, h0, CoreArithmeticNs3666.zero_smul'] using ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20
  have hl : (0 : ℝ) < S.lam i := by exact_mod_cast hpos
  obtain ⟨s0, s1⟩ := abelian_heights_mem_lem_42 T i
  have base := ((convex_measure_iff_lem_88 (T i)).smul (S.lam i)).convex_measure_eq_lem_126 (-⌊(S.lam i : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (T i)⌋)
  simp only [convexMeasureDef_852, ConvexMeasureNs2026.ConvexMeasureNs836, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast hpos.ne' :
    (S.lam i : ℝ≥0) ≠ 0), NNReal.coe_natCast, Int.cast_neg, sub_neg_eq_add] at base ⊢
  refine ⟨base.1, FilteredRingGrading.convex_measure_le_lem_3596 _ ?_, FilteredRingGrading.convex_measure_eq_lem_5914 _ ?_⟩
  · rw [div_le_iff₀ hl]
    linarith
  · rw [lt_div_iff₀ hl]
    linarith
private theorem convex_measure_eq_lem_4294 (T : S.MatrixLinearNs1734) (i : ℕ) : S.d.D (S.convexMeasureDef_852 T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [convexMeasureDef_852, S.d.convex_measure_eq_lem_1554, S.d.convex_measure_eq_lem_822, NNReal.coe_natCast]
  ring
private theorem WittSubspaceNs282.convex_measure_eq_lem_1576 (h : S.WittSubspaceNs282 T) : S.ConvexMeasureNs1540 (S.convexMeasureDef_852 T) := by
  obtain ⟨C, hC⟩ := WittSubspaceNs282.abs_eventually_lem_4 h
  refine ⟨fun i => ((MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator (h.word i)).smul _).convex_measure_eq_lem_126 _,
    ⟨S.lam, fun i => convex_measure_eq_lem_1978 T i, CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S⟩,
    CoreArithmeticNs1618.core_arithmetic_eq_of_tendsto_lem_4 S
      (CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [convexMeasureDef_852, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.convex_measure_eq_lem_3758, CoreArithmeticNs1618.convex_measure_eq_lem_1214,
      ConvexMeasureNs826.convex_measure_eq_lem_1920, NNReal.coe_natCast, mul_one, ← sub_eq_add_neg, ← Int.fract,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i h₁ h₂
    have h_ne_zero_hyp_608 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
    rw [convex_measure_eq_lem_4294, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg h_ne_zero_hyp_608,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.J i)]
    nlinarith [mul_le_mul_of_nonneg_left h₁ h_ne_zero_hyp_608]
theorem WittSubspaceNs282.convex_measure_eq_lem_4712 (h : S.WittSubspaceNs282 T) : S.CoreArithmeticNs42 (S.convexMeasureDef_852 T) (S.core_arithmetic_eq_lem_154 T).1 := by
  obtain ⟨x, hx⟩ := (WittSubspaceNs282.convex_measure_eq_lem_1576 h).core_arithmetic_exists_of_abs_lem ⟨1, .of_forall fun i => by
    simpa using (convex_measure_eq_lem_1978 T i).computable_exists_lem_38.abs_le_lem_2132 (Nat.cast_nonneg _)
      (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A).le⟩
  have ex : ∃ x : S.X, S.CoreArithmeticNs42 (S.convexMeasureDef_852 T) x.1 :=
    ⟨⟨x, ConvexMeasureCalculusNs.core_arithmetic_prop_of_prime_lem_8 (a := 1) ⟨_, hx, .of_forall fun i => by simpa using convex_measure_eq_lem_1978 T i⟩⟩, hx⟩
  rw [core_arithmetic_eq_lem_154, dif_pos ex]
  exact ex.choose_spec
theorem WittSubspaceNs282.convex_measure_le_lem_1920 (h : S.WittSubspaceNs282 T) : S.ht (S.convexMeasureDef_852 T) = -S.matrix_linear_le_lem_12 T := by
  refine tensor_liouville_eq_lem_350 ((WittSubspaceNs282.tendsto_eq_lem_156 h).neg.congr' ?_)
  filter_upwards [CoreArithmeticNs1618.convex_measure_eventually_lem_86 S, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i h₁ h₂
  rw [convex_measure_eq_lem_4294]
  field_simp
theorem WittSubspaceNs282.convex_measure_le_lem_1394 (h : S.WittSubspaceNs282 T) : S.D (S.core_arithmetic_eq_lem_154 T) ≤ -S.matrix_linear_le_lem_12 T :=
  (S.convex_measure_exists_lem_336 (WittSubspaceNs282.convex_measure_eq_lem_4712 h)).trans_eq (WittSubspaceNs282.convex_measure_le_lem_1920 h)
private theorem convex_measure_eq_lem_5658 (T : S.MatrixLinearNs1734) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.matrix_linear_eq_lem_11786 (S.convexMeasureDef_852 T) i =
    (FilteredRingGrading.propIndicator (T i)).convex_measure_eq_lem_126 (-(((⌊(S.lam i : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have hl : (0 : ℝ) < S.lam i := by linarith
  have coeff_ne_zero_of_val_lem : (S.lam i : ℝ≥0) ≠ 0 := by exact_mod_cast hl.ne'
  ext a
  rw [convex_measure_eq_lem_1884 _ hi]
  simp only [convexMeasureDef_852, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 coeff_ne_zero_of_val_lem, NNReal.coe_natCast,
    sub_neg_eq_add]
  congr 1
  field_simp
theorem WittSubspaceNs282.convex_measure_eq_lem_2004 (h : S.WittSubspaceNs282 T) : S.IsCoreArithmeticEqPred10 (S.core_arithmetic_eq_lem_154 T) = (FilteredRingGrading.propIndicator (S.IsSubmoduleIffPred T)).matrix_linear_eq_lem_3254 := by
  obtain ⟨γ, e⟩ : ∃ γ, S.IsCoreArithmeticEqPred10 (S.core_arithmetic_eq_lem_154 T) = (FilteredRingGrading.propIndicator (S.IsSubmoduleIffPred T)).convex_measure_eq_lem_126 γ := ⟨_, by
    rw [← (CoreArithmeticNs42.convex_measure_eq_lem_3210 (WittSubspaceNs282.convex_measure_eq_lem_4712 h)).2,
      S.IrredStruct2.artin_galois_eventually_lem_74 ((CoreArithmeticNs1618.convex_measure_eventually_lem_86 S).mono fun i hi => convex_measure_eq_lem_5658 T hi),
      (S.IrredStruct2.tensor_liouville_eq_of_tendsto_lem_18 (S.IrredStruct2.tensor_liouville_eq_lem_94 T).1 (tendsto_eq_lem_214 R.U (C := 1) ?_)).2,
      (S.IrredStruct2.tensor_liouville_eq_lem_94 T).2]
    filter_upwards [CoreArithmeticNs1618.convex_measure_eventually_lem_86 S] with i hi
    rw [abs_neg, abs_div, abs_of_nonneg (abelian_heights_mem_lem_42 T i).1, Nat.abs_cast, div_le_one (by linarith)]
    exact (abelian_heights_mem_lem_42 T i).2⟩
  rw [← FilteredRingGrading.convex_measure_eq_lem_6644 convex_measure_eq_lem_462 _ γ, ← e, FilteredRingGrading.matrix_linear_eq_lem_3254, convex_measure_eq_zero_lem_260, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
theorem WittSubspaceNs282.convex_measure_le_lem_3492 (h : S.WittSubspaceNs282 T) (x : S.X) :
    ConvexMeasureNs1358.tensorLiouvilleDef_126 (S.core_arithmetic_eq_lem_154 T) x = CoreArithmeticNs3666.tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.IsSubmoduleIffPred T)) (S.IsCoreArithmeticEqPred10 x) := by
  rw [← (convex_measure_eq_lem_4810 (S := S)).tensorLiouvilleDef_126, WittSubspaceNs282.convex_measure_eq_lem_2004 h, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_1172, convex_measure_eq_zero_lem_260, mul_zero,
    add_zero]
theorem WittSubspaceNs282.convex_measure_le_lem_2354 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') :
    dist (S.core_arithmetic_eq_lem_154 T) (S.core_arithmetic_eq_lem_154 T') ^ 2 ≤ convexMeasureDef_34 (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') := by
  rw [← (convex_measure_eq_lem_4810 (S := S)).convex_measure_eq_zero_lem_24, WittSubspaceNs282.convex_measure_eq_lem_2004 h, WittSubspaceNs282.convex_measure_eq_lem_2004 h', ← FilteredRingGrading.tendsto_lt_lem_4]
  exact pow_le_pow_left₀ dist_nonneg (FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_462 (S := S)) _ _) 2
private theorem core_arithmetic_le_lem_1752 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) : u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  have e : ∀ (a b : FilteredRingGrading L) (c : ℝ), a ⊞₂ b.convex_measure_eq_lem_126 c = (a ⊞₂ b).convex_measure_eq_lem_126 c := fun a b c => by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090]
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, e, FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062]
  congr 1
  ring
theorem WittSubspaceNs282.convex_measure_eq_lem_6016 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') :
    (S.core_arithmetic_eq_lem_154 T ⊞ S.core_arithmetic_eq_lem_154 T' : S.X) = S.core_arithmetic_eq_lem_154 (T ⊔ T') ⊞ S.core_arithmetic_eq_lem_154 (T ⊓ T') := by
  refine inj_eq_lem_342 ?_
  rw [(convex_measure_eq_lem_4810 (S := S)).box, (convex_measure_eq_lem_4810 (S := S)).box, WittSubspaceNs282.convex_measure_eq_lem_2004 h, WittSubspaceNs282.convex_measure_eq_lem_2004 h',
    WittSubspaceNs282.convex_measure_eq_lem_2004 (h.abs_eq_lem_14 h'), WittSubspaceNs282.convex_measure_eq_lem_2004 (h.convex_measure_prop_lem_8 h'), core_arithmetic_le_lem_1752, core_arithmetic_le_lem_1752, S.convex_measure_eq_lem_4752, S.convex_measure_eq_lem_2728,
    FilteredRingGrading.abs_eq_lem_1098]
end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
