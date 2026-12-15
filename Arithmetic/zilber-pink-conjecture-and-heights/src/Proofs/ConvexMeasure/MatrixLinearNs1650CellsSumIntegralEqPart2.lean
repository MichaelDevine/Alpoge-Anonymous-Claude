module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
import Proofs.ConvexMeasure.PolynomialRingsNs106OneIntegralEq190Part2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqZeroPart2

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666

theorem sum_integral_eq_lem_12 {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v)
    (c : ι → ℝ) : μ.map (fun x => ∑ i, c i * x i) =
      gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal := by
  exact PolynomialRingsNs106.sum_integral_eq_lem_12 (X := fun i (x : ι → ℝ) => x i) (fun i => measurable_pi_apply i) h c

theorem convex_measure_eq_of_sum_lem_24 {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (v : ι → ℝ≥0) (h : ∀ c : ι → ℝ,
      μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : ι → ℝ := fun i => L (Pi.single i 1)
  have hc : ∀ i, ⇑(L.comp (.single ℝ (fun _ : ι => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [c, mul_comm,
      show (Pi.single i t : ι → ℝ) = t • Pi.single i 1 by ext j; by_cases j = i <;> simp [*]]
  have hL : ⇑L = fun x => ∑ i, c i * x i := funext fun x => by
    rw [← ContinuousLinearMap.sum_comp_single (L := L) (v := x)]
    exact Finset.sum_congr rfl fun i _ => congrFun (hc i) (x i)
  rw [charFunDual_pi]
  simp_rw [charFunDual_eq_charFun_map_one, hc, hL, h, charFun_map_mul, charFun_gaussianReal,
    ← Complex.exp_sum]
  congr 1
  push_cast [Real.coe_toNNReal _ (sq_nonneg _)]
  simp [Finset.sum_div, mul_comm]

variable {L : Type} [CoreArithmeticExtendNs4 L]

theorem PolynomialRingsNs74.convex_measure_ne_zero_lem_122 {y : FilteredRingGrading L} {v : ℝ≥0} (h : y.schemes_curves_eq_lem_2 = gaussianReal 0 v) : PolynomialRingsNs74 y := by
  have core_arithmetic_eq_lem_15176 : norm_integral_eq_of_measurable_lem y ^ 2 = v := by rw [FilteredRingGrading.integral_eq_lem_364, h, PolynomialRingsNs106.integral_eq_lem_190]
  rw [PolynomialRingsNs74, h, core_arithmetic_eq_lem_15176, Real.toNNReal_coe]

theorem PolynomialRingsNs74.coreArithmeticDef_56 {y : FilteredRingGrading L} (h : PolynomialRingsNs74 y) (h0 : y ≠ 0) (a : ℝ) : y.schemes_curves_eq_lem_2 {a} = 0 := by
  have : (norm_integral_eq_of_measurable_lem y ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (pow_pos (dist_pos.2 h0) 2)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) this
  rw [h]; exact measure_singleton a

theorem PolynomialRingsNs74.mass_2 {y : FilteredRingGrading L} (h : PolynomialRingsNs74 y) : mass_2 L = 1 := by
  rw [← FilteredRingGrading.convex_measure_eq_lem_3834 y, h]; simp

theorem PolynomialRingsNs74.convex_measure_prop_lem_1822 {y : FilteredRingGrading L} (h : PolynomialRingsNs74 y) : MatrixLinearNs370.ConvexMeasureExactNs2 y := by
  intro k
  have hm := memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * k : ℕ) : ℝ≥0)
  rw [ENNReal.coe_natCast] at hm
  rw [h, ← Real.sq_sqrt (sq_nonneg (norm_integral_eq_of_measurable_lem y)), Real.sqrt_sq (convex_measure_eq_zero_lem_728 y), PolynomialRingsNs106.measurable_eq_lem_44,
    integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, integral_eq_lem_214]
  refine ⟨?_, le_of_eq (mul_comm _ _)⟩
  refine (hm.integrable_norm_pow'.const_mul (norm_integral_eq_of_measurable_lem y ^ (2 * k))).congr (.of_forall fun t => ?_)
  simp [Real.norm_eq_abs, (even_two_mul k).pow_abs]

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : ConvexMeasureNs992 Ω L)

private theorem sum_mem_lem_1280 {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.core_arithmetic_eq_of_matrix_lem_476 (∑ j ∈ s, g j) = MatrixLinearNs370.core_arithmetic_prop_lem_1546 s fun j => C.core_arithmetic_eq_of_matrix_lem_476 (g j) := by
  rw [MatrixLinearNs370.core_arithmetic_prop_lem_1546, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp [C.convex_measure_eq_zero_lem_44]
  | cons a l ih => simp [C.convex_measure_eq_lem_2026, ih]

private theorem measurable_eq_lem_78 (h : mass_2 L = 1) : IsProbabilityMeasure C.ν := by
  have : C.ν.real Set.univ = 1 := by rw [← C.measurable_eq_fld_4 _ .univ, C.prop_fld_1436]; exact h
  exact ⟨by simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using this⟩

variable {C} {z : FilteredRingGrading L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_measurable_hyp_40 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_measurable_hyp_40 hg eg

private theorem convex_measure_eq_lem_5562 : FilteredRingGrading.complex_analytic_eq_lem_698 (C.core_arithmetic_eq_of_matrix_lem_476 g) z = μ.map fun q => (g' q.1, q.2) := by
  refine FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    C.abs_le_of_measurable_lem_14 g hg eg a,    ← h_measurable_hyp_40 {ω | a ≤ g' ω} b (hg measurableSet_Ici)]
  congr 1

private theorem convex_measure_eq_lem_5226 (b : ℝ≥0) :
    (b • z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).schemes_curves_eq_lem_2 = μ.map fun q => g' q.1 + b * q.2 := by
  have h2 : FilteredRingGrading.complex_analytic_eq_lem_698 z (C.core_arithmetic_eq_of_matrix_lem_476 g) = μ.map fun q => (q.2, g' q.1) := by
    rw [FilteredRingGrading.measurable_tendsto_mono_eq_lem, convex_measure_eq_lem_5562 h_measurable_hyp_40 hg eg, Measure.map_map measurable_swap (by fun_prop)]; rfl
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_898, FilteredRingGrading.convex_measure_eq_lem_14, ← FilteredRingGrading.convex_measure_eq_lem_7410 (C.core_arithmetic_eq_of_matrix_lem_476 g), FilteredRingGrading.convex_measure_eq_lem_6924, h2,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext q; simp [add_comm]

end Cells

section SchemesCurvesNs798
variable {J : Type} [Fintype J] (C : ConvexMeasureNs992 (J → ℝ) L) {x : J → FilteredRingGrading L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.core_arithmetic_eq_of_matrix_lem_476 (f j) = x j)
include hf hx

private theorem sum_eq_lem_834 (a : J → ℝ≥0) :
    ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.core_arithmetic_eq_of_matrix_lem_476 g = MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j => a j • x j := by
  classical
  have key : ∀ s : Finset J, (⇑(∑ j ∈ s, (a j : ℝ) • f j) : (J → ℝ) → ℝ) =ᵐ[C.ν]
      fun q => ∑ j ∈ s, (a j : ℝ) * q j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 C.ν
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add ((a i : ℝ) • f i) (∑ j ∈ s, (a j : ℝ) • f j),
        Lp.coeFn_smul (a i : ℝ) (f i), hf i, ih] with q h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  refine ⟨∑ j, (a j : ℝ) • f j, key _, ?_⟩
  rw [sum_mem_lem_1280]
  exact MatrixLinearNs370.convex_measure_eq_lem_5068 fun j _ => by rw [C.convex_measure_eq_lem_2470, hx]

omit [Fintype J] in
private theorem integral_eq_lem_320 (j k : J) : ∫ q, q j * q k ∂C.ν = tensorLiouvilleDef_126 (x j) (x k) := by
  rw [← hx j, ← hx k, C.convex_measure_eq_lem_5704, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf j, hf k] with q hj hk
  simp [hj, hk, mul_comm]

end SchemesCurvesNs798

theorem measurable_eq_lem_182 {J : Type} [Fintype J] (C : ConvexMeasureNs992 (J → ℝ) L) {x : J → FilteredRingGrading L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.core_arithmetic_eq_of_matrix_lem_476 (f j) = x j)
    {z : FilteredRingGrading L} (hz : ∀ a, C.ConvexMeasureShiftNs2 (z.step a)) (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0),
      PolynomialRingsNs74 (b • z ⊞₂ MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * tensorLiouvilleDef_126 (x j) (x k) + 2 * b * ∑ j, c j * tensorLiouvilleDef_126 (x j) z +
          b ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2).toNNReal := by
  obtain ⟨μ, _, h1, h2, h_measurable_hyp_40, -⟩ := C.convex_measure_eq_of_measurable_lem_46 hz
  have := measurable_eq_lem_78 C (h 0 0).mass_2
  have : IsProbabilityMeasure μ :=
    ⟨by rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, h1,
      measure_univ]⟩
  refine ⟨μ, inferInstance, h1, h_measurable_hyp_40, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have hX : ∀ i, Measurable (X i) := fun i => by cases i <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0,
      μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := sum_eq_lem_834 C hf hx (a ∘ some)
    have hn : PolynomialRingsNs74 _ := h (a ∘ some) (a none)
    rw [← hl, PolynomialRingsNs74] at hn
    refine ⟨_, Eq.trans ?_ hn⟩
    rw [convex_measure_eq_lem_5226 h_measurable_hyp_40 (by fun_prop) eg]
    congr 1; funext q; simp [X, Fintype.sum_option, add_comm]
  have key := PolynomialRingsNs106.sum_integral_eq_lem_12 (μ := μ) hX cone (fun i => i.elim b c)
  have e1 : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = tensorLiouvilleDef_126 (x j) (x k) := fun j k => by
    rw [← integral_eq_lem_320 C hf hx j k, ← h1, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have e2 : ∀ j, ∫ q, q.1 j * q.2 ∂μ = tensorLiouvilleDef_126 (x j) z := fun j => by
    rw [← hx j, FilteredRingGrading.integral_eq_lem_164, convex_measure_eq_lem_5562 h_measurable_hyp_40 (measurable_pi_apply j) (hf j),
      integral_map (by fun_prop) (by fun_prop)]
  have h_finrank_eq_hyp_16 : ∀ j, ∫ q, q.2 * q.1 j ∂μ = tensorLiouvilleDef_126 (x j) z := fun j => by
    rw [← e2 j]; congr 1; funext q; ring
  have matrix_linear_eq_lem_9940 : ∫ q, q.2 * q.2 ∂μ = norm_integral_eq_of_measurable_lem z ^ 2 := by
    rw [FilteredRingGrading.integral_eq_lem_364, ← h2, integral_map measurable_snd.aemeasurable (by fun_prop)]; simp [sq]
  convert key using 2
  · funext q; simp [X, Fintype.sum_option, add_comm]
  · congr 1
    simp only [Fintype.sum_option, X, Option.elim, e1, e2, h_finrank_eq_hyp_16, matrix_linear_eq_lem_9940]
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
    ring_nf
    rw [Finset.sum_mul]

theorem convex_measure_eq_lem_298 {J : Type} [Fintype J] (C : ConvexMeasureNs992 (J → ℝ) L) {x : J → FilteredRingGrading L}
    {f : J → Lp ℝ 2 C.ν} (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.core_arithmetic_eq_of_matrix_lem_476 (f j) = x j)
    (h : ∀ a : J → ℝ≥0, PolynomialRingsNs74 (MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j => a j • x j))
    (matrix_linear_eq_zero_lem_1342 : ∀ j k, j ≠ k → tensorLiouvilleDef_126 (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (norm_integral_eq_of_measurable_lem (x j) ^ 2).toNNReal := by
  have := measurable_eq_lem_78 C (h 0).mass_2
  refine convex_measure_eq_of_sum_lem_24 C.ν _ fun c => ?_
  have cone : ∀ a : J → ℝ≥0, ∃ v : ℝ≥0,
      C.ν.map (fun q => ∑ j, (a j : ℝ) * q j) = gaussianReal 0 v := fun a => by
    obtain ⟨g, eg, hl⟩ := sum_eq_lem_834 C hf hx a
    have hn : PolynomialRingsNs74 _ := h a
    rw [← hl, PolynomialRingsNs74] at hn
    exact ⟨_, (Measure.map_congr eg).symm.trans ((C.measurable_eq_lem_242 g).symm.trans hn)⟩
  rw [sum_integral_eq_lem_12 C.ν cone c]
  congr 1
  simp only [integral_eq_lem_320 C hf hx]
  rw [Finset.sum_congr rfl fun j _ =>
    Finset.sum_eq_single j (fun k _ hk => by rw [matrix_linear_eq_zero_lem_1342 j k (Ne.symm hk), mul_zero]) (by simp)]
  rw [Real.toNNReal_sum_of_nonneg fun j _ => by
    rw [convex_measure_eq_zero_lem_266]; exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [convex_measure_eq_zero_lem_266, ← Real.toNNReal_mul (sq_nonneg _)]
  ring_nf

theorem convex_measure_prop_lem_510 {V V' z : FilteredRingGrading L} (o : FilteredRingGrading.ConvexMeasureShiftNs V V') (k : FilteredRingGrading.WittSubspacePointsNs4 V V' z)
    (h : ∀ a b : ℝ≥0, PolynomialRingsNs74 (a • z ⊞₂ b • V)) (c : ℝ≥0) : PolynomialRingsNs74 (z ⊞₂ c • V') := by
  have comm : FilteredRingGrading.ConvexMeasureNs1104 (fun _ : Unit => V) (fun _ => V') :=
    ⟨fun _ => o, fun _ _ => ⟨o.convex_measure_eq_lem_3640, o.convex_measure_eq_lem_1652⟩⟩
  obtain ⟨C, hc, h_witt_le_hyp⟩ := comm.convex_measure_eq_lem_7418
  obtain ⟨f, hf, h_cont_hyp_40, h_step_hyp_8180⟩ := FilteredRingGrading.convex_measure_eq_lem_4896 C hc ()
  obtain ⟨μ, hμ, -, h_measurable_hyp_40, h_step_hyp_28838⟩ := measurable_eq_lem_182 C (x := fun _ => V) (f := fun _ => f) (fun _ => hf)
    (fun _ => h_cont_hyp_40) (z := z) (fun a => h_witt_le_hyp _ fun _ => k a)
    (fun a b => by simpa [Finset.univ_unique, MatrixLinearNs370.convex_measure_mem_lem_64] using h b (a ()))
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => c * -q () := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, hf] with q h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.neg_apply, h3, smul_eq_mul]
  have hl : C.core_arithmetic_eq_of_matrix_lem_476 ((c : ℝ) • -f) = c • V' := by rw [C.convex_measure_eq_lem_2470, h_step_hyp_8180]
  have matrix_linear_eq_lem_13028 : (1 : ℝ≥0) • z = z := by rw [FilteredRingGrading.convex_measure_eq_lem_14, FilteredRingGrading.convex_measure_eq_lem_7410]
  have e : (z ⊞₂ c • V').schemes_curves_eq_lem_2 = μ.map fun q => ∑ j : Unit, -(c : ℝ) * q.1 j + (1 : ℝ) * q.2 := by
    rw [← matrix_linear_eq_lem_13028, ← hl, convex_measure_eq_lem_5226 h_measurable_hyp_40 (by fun_prop) eg 1]
    congr 1; funext q; simp
  exact PolynomialRingsNs74.convex_measure_ne_zero_lem_122 (e.trans (h_step_hyp_28838 _ 1))

end PlacedTensorLiouville.MatrixLinearNs1650
