module

public import Proofs.ConvexMeasure.HeightsMatrixLinearNs1734
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L] {T K : L} {x : FilteredRingGrading L} {c : ℝ}

theorem convex_measure_le_lem_2190 (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    tensorLiouvilleDef_126 (propIndicator T) x - tensorLiouvilleDef_126 (propIndicator K) x ≤ c * (val T - val K) := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : tensor_liouville_le_lem_2 K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [convex_measure_lt_lem_302 ha]; exact le_top
    · rw [convex_measure_le_lem_886 ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := convex_measure_le_lem_610 le
  rwa [integral_le_lem_54, card_sum_eq_lem_40] at mean

theorem convex_measure_le_lem_3450 (h : K ≤ T) (hc : T ≤ x.step c) : c * (val T - val K) ≤ tensorLiouvilleDef_126 (propIndicator T) x - tensorLiouvilleDef_126 (propIndicator K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ tensor_liouville_le_lem_2 K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [convex_measure_lt_lem_302 ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [convex_measure_le_lem_886 ha]; exact bot_le
  have mean := convex_measure_le_lem_610 le
  rwa [integral_le_lem_54, card_sum_eq_lem_40] at mean

private theorem convex_measure_le_lem_1358 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (propIndicator T).step a ⊓ (propIndicator K).step b ≤ (propIndicator (T ⊔ K)).step a ⊓ (propIndicator (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((propIndicator T).anti h)).trans ?_)
  · simp only [convex_measure_le_lem_1502]
    split_ifs <;> simp
  · simp only [convex_measure_le_lem_1502]
    split_ifs <;> simp

theorem abs_eq_lem_1098 (T K : L) : propIndicator T ⊞₂ propIndicator K = propIndicator (T ⊔ K) ⊞₂ propIndicator (T ⊓ K) := by
  refine convex_measure_le_lem_930 (fun c => ?_) ?_
  · rw [convex_measure_prop_lem_1492, convex_measure_prop_lem_1492]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (convex_measure_le_lem_1358 T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact convex_measure_le_lem_1358 K T h
  · simp only [convex_measure_eq_lem_1062, convex_measure_eq_lem_3758, ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30, le_refl]

theorem convex_measure_le_lem_2156 (x y : FilteredRingGrading L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  convex_measure_le_lem_2472 x y a b

end PlacedTensorLiouville.FilteredRingGrading

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}

theorem convex_measure_eq_lem_462 : PlacedTensorLiouville.mass_2 S.ConvexMeasureStruct42 = 1 :=
  tendsto_nhds_unique S.IrredStruct2.tendsto_eq_lem_452 (by simpa only [CoreArithmeticNs1618.convex_measure_eq_lem_1214] using tendsto_const_nhds)

private theorem convex_measure_eq_lem_2474 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.matrix_linear_eq_lem_11786 y i) (S.matrix_linear_eq_lem_11786 y' i) = dist (y i) (y' i) / S.lam i := by
  rw [matrix_linear_eq_lem_11786, matrix_linear_eq_lem_11786, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem convex_measure_eq_lem_954 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.matrix_linear_eq_lem_11786 y i) (S.matrix_linear_eq_lem_11786 y' i) = CoreArithmeticNs3666.tensorLiouvilleDef_126 (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [matrix_linear_eq_lem_11786, matrix_linear_eq_lem_11786, convex_measure_eq_lem_1146, convex_measure_eq_lem_5064, NNReal.coe_inv, NNReal.coe_natCast]
  ring

private theorem convex_measure_le_lem_1646 (y : ℕ → S.A.M.F) (i : ℕ) : (S.matrix_linear_eq_lem_11786 y i).integrable_integral_eq_of_tendsto_lem = (y i).integrable_integral_eq_of_tendsto_lem / S.lam i := by
  rw [matrix_linear_eq_lem_11786, FilteredRingGrading.integral_le_lem_12, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem convex_measure_eq_lem_1884 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.matrix_linear_eq_lem_11786 y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [matrix_linear_eq_lem_11786, FilteredRingGrading.convex_measure_eq_lem_7182 ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]

private theorem convex_measure_prop_lem_1350 {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    FilteredRingGrading.TensorLiouvilleNs82 R.U (S.matrix_linear_eq_lem_11786 y) := by
  refine .convex_measure_prop_lem_4 (a + 1) ?_
  filter_upwards [h, S.convex_measure_eventually_lem_86] with i hi h₁
  refine ((hi.computable_exists_lem_38.smul _).mono ?_).convex_measure_le_lem_2782
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem CoreArithmeticNs42.tensor_liouville_eq_lem_620 (h : S.CoreArithmeticNs42 y x.1) : FilteredRingGrading.TensorLiouvilleNs82 R.U (S.matrix_linear_eq_lem_11786 y) := by
  refine .tensor_liouville_prop_lem_4 fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, convexMeasureDef_462⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.matrix_linear_eq_lem_11786 y', convex_measure_prop_lem_1350 convexMeasureDef_462, ?_⟩
  simp only [convex_measure_eq_lem_2474]
  exact (h.tendsto_eq_lem_554 rep).eventually_le_const close

theorem CoreArithmeticNs42.convex_measure_eq_lem_3210 (h : S.CoreArithmeticNs42 y x.1) : FilteredRingGrading.TensorLiouvilleNs82 R.U (S.matrix_linear_eq_lem_11786 y) ∧ S.IrredStruct2.convexMeasureDef_2 (S.matrix_linear_eq_lem_11786 y) = S.IsCoreArithmeticEqPred10 x := by
  refine ⟨h.tensor_liouville_eq_lem_620, dist_eq_zero.1 ?_⟩
  have lim := S.IrredStruct2.tendsto_eq_lem_554 h.tensor_liouville_eq_lem_620 (CoreArithmeticNs42.tensor_liouville_eq_lem_620 (S.prime_eq_lem_232 x))
  simp only [convex_measure_eq_lem_2474] at lim
  exact (tendsto_nhds_unique lim (h.tendsto_eq_lem_554 (S.prime_eq_lem_232 x))).trans (dist_self _)

theorem convex_measure_eq_lem_4810 : ConvexMeasureNs964 S.IsCoreArithmeticEqPred10 := by
  refine ⟨fun x z => ?_⟩
  have lim := S.IrredStruct2.tendsto_eq_lem_540 (CoreArithmeticNs42.tensor_liouville_eq_lem_620 (S.prime_eq_lem_232 x)) (CoreArithmeticNs42.tensor_liouville_eq_lem_620 (S.prime_eq_lem_232 z))
  simp only [convex_measure_eq_lem_954] at lim
  exact tendsto_nhds_unique lim (CoreArithmeticNs42.tendsto_eq_lem_540 (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 z))

theorem convex_measure_eq_zero_lem_260 (x : S.X) : (S.IsCoreArithmeticEqPred10 x).integrable_integral_eq_of_tendsto_lem = 0 := by
  have lim := S.IrredStruct2.tendsto_eventually_lem_26 (CoreArithmeticNs42.tensor_liouville_eq_lem_620 (S.prime_eq_lem_232 x))
  simp only [convex_measure_le_lem_1646] at lim
  exact tendsto_nhds_unique lim (S.prime_eq_lem_232 x).1.mean.tendsto_div_nhds_zero

theorem inj_eq_lem_342 : Function.Injective S.IsCoreArithmeticEqPred10 := fun x z h =>
  dist_eq_zero.1 (by rw [← convex_measure_eq_lem_4810.convex_measure_eq_zero_lem_24, h, dist_self])

private theorem mono_eventually_lem_4 (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.IsSubmoduleIffPred T ≤ S.IsSubmoduleIffPred T' :=
  S.IrredStruct2.tendsto_iff_lem_10.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (convex_measure_eq_zero_lem_766 hi).symm))

theorem CoreArithmeticNs42.convex_measure_le_lem_1098 (h : S.CoreArithmeticNs42 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.IsSubmoduleIffPred (fun i => (y i).step (b i)) ≤ (S.IsCoreArithmeticEqPred10 x).step β := by
  rw [← h.convex_measure_eq_lem_3210.2, S.IrredStruct2.tensor_liouville_mem_lem_18 h.tensor_liouville_eq_lem_620]
  refine le_iInf₂ fun c hc => mono_eventually_lem_4 ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.convex_measure_eventually_lem_86] with i hi h₁
  rw [convex_measure_eq_lem_1884 y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)

theorem CoreArithmeticNs42.convex_measure_le_of_tendsto_lem_34 (h : S.CoreArithmeticNs42 y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.IsCoreArithmeticEqPred10 x).step β ≤ S.IsSubmoduleIffPred fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.convex_measure_eq_lem_3210.2, S.IrredStruct2.tensor_liouville_mem_lem_18 h.tensor_liouville_eq_lem_620]
  refine (iInf₂_le c hc').trans (mono_eventually_lem_4 ?_)
  filter_upwards [hb.eventually_le_const hc, S.convex_measure_eventually_lem_86] with i hi h₁
  rw [convex_measure_eq_lem_1884 y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)

private theorem convex_measure_eventually_lem_96 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.tendsto_eventually_lem_16.atTop_mul_atTop₀ ConvexMeasureNs2052.tendsto_abs_eventually_lem_2).eventually_ge_atTop c

private theorem WittSubspaceNs282.convex_measure_eventually_lem_30 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', convex_measure_eventually_lem_96 (S := S) 4] with i hi hi' four
  have main := S.d.matrix_card_le_lem_2 (h.word i) (h'.word i)
  have defect : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith

theorem WittSubspaceNs282.abs_eq_lem_14 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : S.WittSubspaceNs282 (T ⊔ T') :=
  ⟨fun i => MatrixLinearNs110.convex_measure_eq_lem_6516 (h.word i) (h'.word i), (h.convex_measure_eventually_lem_30 h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (MatrixLinearNs110.convex_measure_eq_lem_690 (h.word i) (h'.word i))))⟩

theorem WittSubspaceNs282.convex_measure_prop_lem_8 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : S.WittSubspaceNs282 (T ⊓ T') :=
  ⟨fun i => MatrixLinearNs110.convex_measure_eq_lem_690 (h.word i) (h'.word i), (h.convex_measure_eventually_lem_30 h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (MatrixLinearNs110.convex_measure_eq_lem_6516 (h.word i) (h'.word i))))⟩

private theorem WittSubspaceNs282.abs_eventually_lem_4 (h : S.WittSubspaceNs282 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith

theorem WittSubspaceNs282.tendsto_eq_lem_156 (h : S.WittSubspaceNs282 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.matrix_linear_le_lem_12 T)) := by
  obtain ⟨C, hC⟩ := h.abs_eventually_lem_4
  refine tendsto_eq_lem_214 R.U (C := C) ?_
  filter_upwards [hC, convex_measure_eventually_lem_96 (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]

private theorem convex_measure_iff_lem_88 (U : S.A.M.Sub Unit) : ConvexMeasureNs2026.ConvexMeasureNs836 (FilteredRingGrading.propIndicator U) 1 := by
  refine ⟨fun a => ?_, FilteredRingGrading.convex_measure_le_lem_3596 U (by simp), FilteredRingGrading.convex_measure_eq_lem_5914 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, low, high]

private theorem abelian_heights_mem_lem_42 (T : S.MatrixLinearNs1734) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (T i) := CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (T i)
  have h₁ : ConvexMeasureNs826.matrixLinearDef_900 (T i) ≤ 1 := (CoreArithmeticExtendNs4.convex_measure_le_lem_156 (T i)).trans_eq (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩

theorem convex_measure_eq_lem_1978 (T : S.MatrixLinearNs1734) (i : ℕ) : ConvexMeasureNs2026.ConvexMeasureNs836 (S.convexMeasureDef_852 T i) (S.lam i) := by
  have convexMeasureDef_462 := (convex_measure_iff_lem_88 (T i)).smul (S.lam i)
  have shift := abelian_heights_mem_lem_42 T i
  refine ⟨?_, ?_, convexMeasureDef_462.computable_exists_lem_38.high _ ?_⟩
  · simpa only [convexMeasureDef_852, Int.cast_neg] using (convexMeasureDef_462.convex_measure_eq_lem_126 (-⌊(S.lam i : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (T i)⌋)).1
  · rw [convexMeasureDef_852, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_zero_lem_1130]
    split_ifs
    · exact FilteredRingGrading.convex_measure_lt_lem_302 (by linarith [shift.2])
    · exact FilteredRingGrading.convex_measure_le_lem_3596 _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]

private theorem convex_measure_eq_lem_6132 (T : S.MatrixLinearNs1734) (i : ℕ) : (S.convexMeasureDef_852 T i).integrable_integral_eq_of_tendsto_lem = Int.fract (S.lam i * ConvexMeasureNs826.matrixLinearDef_900 (T i)) := by
  rw [convexMeasureDef_852, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.convex_measure_eq_lem_3758, CoreArithmeticNs1618.convex_measure_eq_lem_1214, Int.fract, ConvexMeasureNs826.convex_measure_eq_lem_1920,
    NNReal.coe_natCast]
  ring

private theorem convex_measure_eq_lem_4294 (T : S.MatrixLinearNs1734) (i : ℕ) : S.d.D (S.convexMeasureDef_852 T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [convexMeasureDef_852, S.d.convex_measure_eq_lem_1554, S.d.convex_measure_eq_lem_822, NNReal.coe_natCast, mul_neg]

private theorem WittSubspaceNs282.convex_measure_eq_lem_1576 (h : S.WittSubspaceNs282 T) : S.ConvexMeasureNs1540 (S.convexMeasureDef_852 T) := by
  refine ⟨fun i => ((MatrixLinearNs110.ConvexMeasureReductionNs2.propIndicator (h.word i)).smul _).convex_measure_eq_lem_126 _, ⟨S.lam, convex_measure_eq_lem_1978 T, CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S⟩,
    CoreArithmeticNs1618.core_arithmetic_eq_of_tendsto_lem_4 S (CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [convex_measure_eq_lem_6132, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.abs_eventually_lem_4
    refine .of_bound C ?_
    filter_upwards [hC, CoreArithmeticNs1618.convex_measure_eventually_lem_100 S] with i hi pos
    rw [convex_measure_eq_lem_4294, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)

theorem WittSubspaceNs282.convex_measure_eq_lem_4712 (h : S.WittSubspaceNs282 T) : S.CoreArithmeticNs42 (S.convexMeasureDef_852 T) (S.core_arithmetic_eq_lem_154 T).1 := by
  obtain ⟨w, hw⟩ := h.convex_measure_eq_lem_1576.core_arithmetic_exists_of_abs_lem ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (convex_measure_eq_lem_1978 T i).computable_exists_lem_38.abs_le_lem_2132 (Nat.cast_nonneg _) (CoreArithmeticNs1618.convex_measure_eq_lem_1214 S.A).le⟩
  have bdd : w ∈ S.ConvexMeasureCalculusNs 1 := ⟨_, hw, .of_forall fun i => by simpa using convex_measure_eq_lem_1978 T i⟩
  have ex : ∃ x : S.X, S.CoreArithmeticNs42 (S.convexMeasureDef_852 T) x.1 := ⟨⟨w, ConvexMeasureCalculusNs.core_arithmetic_prop_of_prime_lem_8 bdd⟩, hw⟩
  rw [core_arithmetic_eq_lem_154, dite_eq_left ex]
  exact ex.choose_spec

theorem WittSubspaceNs282.convex_measure_le_lem_1920 (h : S.WittSubspaceNs282 T) : S.ht (S.convexMeasureDef_852 T) = -S.matrix_linear_le_lem_12 T := by
  refine tensor_liouville_eq_lem_350 (h.tendsto_eq_lem_156.neg.congr' ?_)
  filter_upwards [S.convex_measure_eventually_lem_86] with i h₁
  rw [convex_measure_eq_lem_4294, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]

theorem WittSubspaceNs282.convex_measure_le_lem_1394 (h : S.WittSubspaceNs282 T) : S.D (S.core_arithmetic_eq_lem_154 T) ≤ -S.matrix_linear_le_lem_12 T := (S.convex_measure_exists_lem_336 h.convex_measure_eq_lem_4712).trans_eq h.convex_measure_le_lem_1920

private theorem convex_measure_eq_lem_5658 (T : S.MatrixLinearNs1734) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.matrix_linear_eq_lem_11786 (S.convexMeasureDef_852 T) i =
    (FilteredRingGrading.propIndicator (T i)).convex_measure_eq_lem_126 (-(((⌊(S.lam i : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [convex_measure_eq_lem_1884 _ hi, convexMeasureDef_852, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 ne, NNReal.coe_natCast]
  congr 1
  field_simp

private theorem tendsto_eq_lem_510 (T : S.MatrixLinearNs1734) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.IsSubmoduleIffPred T))) := by
  have small := CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (f := fun i => Int.fract (S.lam i * ConvexMeasureNs826.matrixLinearDef_900 (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.IrredStruct2.tendsto_eq_lem_292 T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.convex_measure_eventually_lem_86] with i h₁
  rw [Int.fract, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  field_simp
  ring

theorem WittSubspaceNs282.convex_measure_eq_lem_2004 (h : S.WittSubspaceNs282 T) : S.IsCoreArithmeticEqPred10 (S.core_arithmetic_eq_lem_154 T) = (FilteredRingGrading.propIndicator (S.IsSubmoduleIffPred T)).matrix_linear_eq_lem_3254 := by
  rw [← h.convex_measure_eq_lem_4712.convex_measure_eq_lem_3210.2, S.IrredStruct2.artin_galois_eventually_lem_74 (S.convex_measure_eventually_lem_86.mono fun _ => convex_measure_eq_lem_5658 T),
    (S.IrredStruct2.tensor_liouville_eq_of_tendsto_lem_18 (S.IrredStruct2.tensor_liouville_eq_lem_94 T).1 (tendsto_eq_lem_510 T).neg).2, (S.IrredStruct2.tensor_liouville_eq_lem_94 T).2, FilteredRingGrading.matrix_linear_eq_lem_3254,
    FilteredRingGrading.convex_measure_eq_lem_3758]

theorem WittSubspaceNs282.convex_measure_le_lem_3492 (h : S.WittSubspaceNs282 T) (x : S.X) : ConvexMeasureNs1358.tensorLiouvilleDef_126 (S.core_arithmetic_eq_lem_154 T) x = CoreArithmeticNs3666.tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.IsSubmoduleIffPred T)) (S.IsCoreArithmeticEqPred10 x) := by
  rw [← convex_measure_eq_lem_4810.tensorLiouvilleDef_126, h.convex_measure_eq_lem_2004, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_1172, convex_measure_eq_zero_lem_260, mul_zero, add_zero]

theorem WittSubspaceNs282.convex_measure_le_lem_2354 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : dist (S.core_arithmetic_eq_lem_154 T) (S.core_arithmetic_eq_lem_154 T') ^ 2 ≤ convexMeasureDef_34 (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') := by
  rw [← convex_measure_eq_lem_4810.convex_measure_eq_zero_lem_24, h.convex_measure_eq_lem_2004, h'.convex_measure_eq_lem_2004, ← FilteredRingGrading.tendsto_lt_lem_4]
  exact pow_le_pow_left₀ dist_nonneg (FilteredRingGrading.abs_le_lem_1176 convex_measure_eq_lem_462 _ _) 2

private theorem core_arithmetic_le_lem_1752 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) : u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

theorem WittSubspaceNs282.convex_measure_eq_lem_6016 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') :
    (S.core_arithmetic_eq_lem_154 T ⊞ S.core_arithmetic_eq_lem_154 T' : S.X) = S.core_arithmetic_eq_lem_154 (T ⊔ T') ⊞ S.core_arithmetic_eq_lem_154 (T ⊓ T') := by
  refine inj_eq_lem_342 ?_
  rw [convex_measure_eq_lem_4810.box, convex_measure_eq_lem_4810.box, h.convex_measure_eq_lem_2004, h'.convex_measure_eq_lem_2004, (h.abs_eq_lem_14 h').convex_measure_eq_lem_2004, (h.convex_measure_prop_lem_8 h').convex_measure_eq_lem_2004, core_arithmetic_le_lem_1752, core_arithmetic_le_lem_1752,
    S.convex_measure_eq_lem_4752, S.convex_measure_eq_lem_2728, FilteredRingGrading.abs_eq_lem_1098]

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
