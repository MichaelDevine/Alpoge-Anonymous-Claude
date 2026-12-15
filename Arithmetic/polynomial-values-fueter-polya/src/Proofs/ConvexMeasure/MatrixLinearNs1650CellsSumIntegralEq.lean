module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
import Proofs.ConvexMeasure.PolynomialRingsNs106OneIntegralEq190
import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqZero

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666

theorem sum_integral_eq_lem_12 {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun x => ∑ i, (a i : ℝ) * x i) = gaussianReal 0 v) (c : ι → ℝ) :
    μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ x, x i * x k ∂μ).toNNReal :=
  PolynomialRingsNs106.sum_integral_eq_lem_12 (X := fun i (x : ι → ℝ) => x i) measurable_pi_apply h c

theorem convex_measure_eq_of_sum_lem_24 {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] (v : ι → ℝ≥0)
    (h : ∀ c : ι → ℝ, μ.map (fun x => ∑ i, c i * x i) = gaussianReal 0 (∑ i, (c i ^ 2).toNNReal * v i)) :
    μ = Measure.pi fun i => gaussianReal 0 (v i) := by
  classical
  refine Measure.ext_of_charFunDual (funext fun φ => ?_)
  set c : ι → ℝ := fun i => φ (Pi.single i 1) with hc
  have form : ⇑φ = fun x => ∑ i, c i * x i := funext fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, _root_.map_smul, smul_eq_mul, hc, mul_comm]
  have single : ∀ i, ⇑(φ.comp (.single ℝ (fun _ => ℝ) i)) = (c i * ·) := fun i => funext fun t => by
    simp [form, Pi.single_apply]
  rw [charFunDual_pi]
  simp only [charFunDual_eq_charFun_map_one, single, gaussianReal_map_const_mul]
  rw [form, h]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Real.coe_toNNReal _ (sq_nonneg _)]

variable {L : Type} [CoreArithmeticExtendNs4 L]

theorem PolynomialRingsNs74.convex_measure_ne_zero_lem_122 {y : FilteredRingGrading L} {v : ℝ≥0} (h : y.schemes_curves_eq_lem_2 = gaussianReal 0 v) : PolynomialRingsNs74 y := by
  rw [PolynomialRingsNs74, FilteredRingGrading.integral_eq_lem_364, h, PolynomialRingsNs106.integral_eq_lem_190, Real.toNNReal_coe]
theorem PolynomialRingsNs74.coreArithmeticDef_56 {y : FilteredRingGrading L} (h : PolynomialRingsNs74 y) (h0 : y ≠ 0) (a : ℝ) : y.schemes_curves_eq_lem_2 {a} = 0 := by
  have pos : 0 < norm_integral_eq_of_measurable_lem y ^ 2 := pow_pos ((convex_measure_eq_zero_lem_728 y).lt_of_ne' (mt convex_measure_iff_lem_82.1 h0)) 2
  have := nullSingletonClass_gaussianReal (μ := 0) (Real.toNNReal_pos.2 pos).ne'
  rw [h, measure_singleton]
theorem PolynomialRingsNs74.mass_2 {y : FilteredRingGrading L} (h : PolynomialRingsNs74 y) : mass_2 L = 1 := by
  rw [← FilteredRingGrading.convex_measure_eq_lem_3834 y, h, probReal_univ]
theorem PolynomialRingsNs74.convex_measure_prop_lem_1822 {y : FilteredRingGrading L} (h : PolynomialRingsNs74 y) : MatrixLinearNs370.ConvexMeasureExactNs2 y := fun k => by
  rw [h, PolynomialRingsNs106.measurable_eq_lem_44, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, mul_pow, integral_const_mul, integral_eq_lem_214]
  exact ⟨(integrable_eq_lem_248 _).const_mul _, (mul_comm _ _).le⟩

section Cells
variable {Ω : Type} [MeasurableSpace Ω] (C : ConvexMeasureNs992 Ω L)

private theorem sum_mem_lem_1280 {J : Type} (s : Finset J) (g : J → Lp ℝ 2 C.ν) :
    C.core_arithmetic_eq_of_matrix_lem_476 (∑ j ∈ s, g j) = MatrixLinearNs370.core_arithmetic_prop_lem_1546 s fun j => C.core_arithmetic_eq_of_matrix_lem_476 (g j) := by
  rw [MatrixLinearNs370.core_arithmetic_prop_lem_1546, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact C.convex_measure_eq_zero_lem_44
  | cons j l ih => rw [List.map_cons, List.sum_cons, C.convex_measure_eq_lem_2026, ih, List.map_cons, List.foldr_cons]

private theorem measurable_eq_lem_78 (h : mass_2 L = 1) : IsProbabilityMeasure C.ν :=
  isProbabilityMeasure_iff_real.2 (by rw [← C.measurable_eq_fld_4 _ .univ, C.prop_fld_1436]; exact h)

variable {C} {z : FilteredRingGrading L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (h_measurable_hyp_40 : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  {g : Lp ℝ 2 C.ν} {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include h_measurable_hyp_40 hg eg

private theorem convex_measure_eq_lem_5562 : FilteredRingGrading.complex_analytic_eq_lem_698 (C.core_arithmetic_eq_of_matrix_lem_476 g) z = μ.map fun q => (g' q.1, q.2) :=
  FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.abs_le_of_measurable_lem_14 g hg eg]
    exact h_measurable_hyp_40 _ _ (hg measurableSet_Ici)

private theorem convex_measure_eq_lem_5226 (b : ℝ≥0) : (b • z ⊞₂ C.core_arithmetic_eq_of_matrix_lem_476 g).schemes_curves_eq_lem_2 = μ.map fun q => g' q.1 + b * q.2 := by
  have scale := FilteredRingGrading.convex_measure_eq_lem_6924 1 b (C.core_arithmetic_eq_of_matrix_lem_476 g) z
  rw [FilteredRingGrading.convex_measure_eq_lem_7410, ← FilteredRingGrading.convex_measure_eq_lem_14, convex_measure_eq_lem_5562 h_measurable_hyp_40 hg eg, Measure.map_map (by fun_prop) (by fun_prop)] at scale
  rw [convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_zero_lem_898, scale, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, NNReal.coe_one, one_mul]

end Cells

section SchemesCurvesNs798
variable {J : Type} [Fintype J] (C : ConvexMeasureNs992 (J → ℝ) L) {x : J → FilteredRingGrading L} {f : J → Lp ℝ 2 C.ν}
  (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.core_arithmetic_eq_of_matrix_lem_476 (f j) = x j)
include hf hx

private theorem sum_eq_lem_834 (a : J → ℝ≥0) : ∃ g : Lp ℝ 2 C.ν, (g =ᵐ[C.ν] fun q => ∑ j, (a j : ℝ) * q j) ∧
    C.core_arithmetic_eq_of_matrix_lem_476 g = MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j => a j • x j := by
  refine ⟨∑ j, (a j : ℝ) • f j, ?_, by simp only [sum_mem_lem_1280, C.convex_measure_eq_lem_2470, hx]⟩
  have term : ∀ j, ⇑((a j : ℝ) • f j) =ᵐ[C.ν] fun q => (a j : ℝ) * q j :=
    fun j => (Lp.coeFn_smul _ _).trans ((hf j).const_smul (a j : ℝ))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j => (a j : ℝ) • f j, ae_all_iff.2 term] with q sum hq
  rw [sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hq j

omit [Fintype J] in
private theorem integral_eq_lem_320 (j k : J) : ∫ q, q j * q k ∂C.ν = tensorLiouvilleDef_126 (x j) (x k) := by
  rw [← hx, ← hx, FilteredRingGrading.integral_eq_lem_164, C.convex_measure_eq_lem_5562, Measure.map_congr ((hf j).prodMk (hf k)),
    integral_map (by fun_prop) (by fun_prop)]

end SchemesCurvesNs798

theorem measurable_eq_lem_182 {J : Type} [Fintype J] (C : ConvexMeasureNs992 (J → ℝ) L) {x : J → FilteredRingGrading L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.core_arithmetic_eq_of_matrix_lem_476 (f j) = x j) {z : FilteredRingGrading L} (hz : ∀ a, C.ConvexMeasureShiftNs2 (z.step a))
    (h : ∀ (a : J → ℝ≥0) (b : ℝ≥0), PolynomialRingsNs74 (b • z ⊞₂ MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j => a j • x j)) :
    ∃ μ : Measure ((J → ℝ) × ℝ), IsProbabilityMeasure μ ∧ μ.map Prod.fst = C.ν ∧
      (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
      ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ j, c j * q.1 j + b * q.2) = gaussianReal 0
        (∑ j, ∑ k, c j * c k * tensorLiouvilleDef_126 (x j) (x k) + 2 * b * ∑ j, c j * tensorLiouvilleDef_126 (x j) z + b ^ 2 * norm_integral_eq_of_measurable_lem z ^ 2).toNNReal := by
  obtain ⟨μ, _, fst, snd, h_measurable_hyp_40, -⟩ := C.convex_measure_eq_of_measurable_lem_46 hz
  have normDef_24 : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 (by
    rw [← (h 0 0).mass_2, ← FilteredRingGrading.convex_measure_eq_lem_3834 z, ← snd, map_measureReal_apply measurable_snd .univ, Set.preimage_univ])
  refine ⟨μ, normDef_24, fst, h_measurable_hyp_40, fun c b => ?_⟩
  let X : Option J → (J → ℝ) × ℝ → ℝ := fun i q => i.elim q.2 q.1
  have measurable_exp_eq_of_cont_lem_2 : ∀ i, Measurable (X i) := by rintro (_ | j) <;> simp only [X, Option.elim] <;> fun_prop
  have cone : ∀ a : Option J → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun q => ∑ i, (a i : ℝ) * X i q) = gaussianReal 0 v := by
    intro a
    obtain ⟨g, eg, core_arithmetic_eq_of_matrix_lem_476⟩ := sum_eq_lem_834 C hf hx fun j => a (some j)
    have normal := h (fun j => a (some j)) (a none)
    rw [PolynomialRingsNs74, ← core_arithmetic_eq_of_matrix_lem_476, convex_measure_eq_lem_5226 h_measurable_hyp_40 (by fun_prop) eg] at normal
    exact ⟨_, by simpa only [Fintype.sum_option, X, Option.elim, add_comm] using normal⟩
  have matrixDef_400 : ∀ j k, ∫ q, q.1 j * q.1 k ∂μ = tensorLiouvilleDef_126 (x j) (x k) := fun j k => by
    rw [← integral_eq_lem_320 C hf hx, ← fst, integral_map (by fun_prop) (by fun_prop)]
  have xz : ∀ j, ∫ q, q.1 j * q.2 ∂μ = tensorLiouvilleDef_126 (x j) z := fun j => by
    rw [← hx, FilteredRingGrading.integral_eq_lem_164, convex_measure_eq_lem_5562 h_measurable_hyp_40 (measurable_pi_apply j) (hf j), integral_map (by fun_prop) (by fun_prop)]
  have polynomial_rings_eq_lem_4492 : ∀ j, ∫ q, q.2 * q.1 j ∂μ = tensorLiouvilleDef_126 (x j) z := fun j => by simpa only [mul_comm] using xz j
  have submoduleDef_176 : ∫ q, q.2 * q.2 ∂μ = norm_integral_eq_of_measurable_lem z ^ 2 := by
    rw [FilteredRingGrading.integral_eq_lem_364, ← snd, integral_map (by fun_prop) (by fun_prop)]
    simp only [sq]
  have law := PolynomialRingsNs106.sum_integral_eq_lem_12 measurable_exp_eq_of_cont_lem_2 cone fun i => i.elim b c
  simp only [Fintype.sum_option, X, Option.elim, matrixDef_400, xz, polynomial_rings_eq_lem_4492, submoduleDef_176, Finset.sum_add_distrib] at law
  simp only [add_comm (∑ j, c j * _) (b * _)]
  rw [law]
  congr 2
  simp only [mul_comm (c _) b, mul_assoc, ← Finset.mul_sum]
  ring

theorem convex_measure_eq_lem_298 {J : Type} [Fintype J] (C : ConvexMeasureNs992 (J → ℝ) L) {x : J → FilteredRingGrading L} {f : J → Lp ℝ 2 C.ν}
    (hf : ∀ j, f j =ᵐ[C.ν] fun q => q j) (hx : ∀ j, C.core_arithmetic_eq_of_matrix_lem_476 (f j) = x j)
    (h : ∀ a : J → ℝ≥0, PolynomialRingsNs74 (MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j => a j • x j))
    (matrix_linear_eq_zero_lem_1342 : ∀ j k, j ≠ k → tensorLiouvilleDef_126 (x j) (x k) = 0) :
    C.ν = Measure.pi fun j => gaussianReal 0 (norm_integral_eq_of_measurable_lem (x j) ^ 2).toNNReal := by
  have := measurable_eq_lem_78 C (h 0).mass_2
  refine convex_measure_eq_of_sum_lem_24 _ _ fun c => (sum_integral_eq_lem_12 C.ν (fun a => ?_) c).trans ?_
  · obtain ⟨g, eg, core_arithmetic_eq_of_matrix_lem_476⟩ := sum_eq_lem_834 C hf hx a
    have normal := h a
    rw [PolynomialRingsNs74, ← core_arithmetic_eq_of_matrix_lem_476, C.measurable_eq_lem_242, Measure.map_congr eg] at normal
    exact ⟨_, normal⟩
  · have diag : ∀ j, ∑ k, c j * c k * tensorLiouvilleDef_126 (x j) (x k) = c j ^ 2 * norm_integral_eq_of_measurable_lem (x j) ^ 2 := fun j => by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => by rw [matrix_linear_eq_zero_lem_1342 j k hk.symm, mul_zero],
        convex_measure_eq_zero_lem_266, ← sq]
    simp only [integral_eq_lem_320 C hf hx, diag, ← Real.toNNReal_mul (sq_nonneg _)]
    rw [Real.toNNReal_sum_of_nonneg fun j _ => by positivity]

theorem convex_measure_prop_lem_510 {V V' z : FilteredRingGrading L} (o : FilteredRingGrading.ConvexMeasureShiftNs V V') (k : FilteredRingGrading.WittSubspacePointsNs4 V V' z)
    (h : ∀ a b : ℝ≥0, PolynomialRingsNs74 (a • z ⊞₂ b • V)) (c : ℝ≥0) : PolynomialRingsNs74 (z ⊞₂ c • V') := by
  have comm : FilteredRingGrading.ConvexMeasureNs1104 (fun _ : Unit => V) fun _ => V' := ⟨fun _ => o, fun _ _ => ⟨o.convex_measure_eq_lem_3640, o.convex_measure_eq_lem_1652⟩⟩
  obtain ⟨C, coord, polynomial_rings_prop_lem_2038⟩ := comm.convex_measure_eq_lem_7418
  obtain ⟨f, coreArithmeticDef_570, core_arithmetic_eq_of_matrix_lem_476, artin_galois_le_lem_2984⟩ := FilteredRingGrading.convex_measure_eq_lem_4896 C coord ()
  obtain ⟨μ, _, -, h_measurable_hyp_40, law⟩ := measurable_eq_lem_182 C (x := fun _ => V) (f := fun _ => f) (fun _ => coreArithmeticDef_570) (fun _ => core_arithmetic_eq_of_matrix_lem_476)
    (fun a => polynomial_rings_prop_lem_2038 _ fun _ => k a) fun a b => by simpa using h b (a ())
  have eg : ⇑((c : ℝ) • -f) =ᵐ[C.ν] fun q => ∑ j, -(c : ℝ) * q j := by
    filter_upwards [Lp.coeFn_smul (c : ℝ) (-f), Lp.coeFn_neg f, coreArithmeticDef_570] with q h₁ h₂ h₃
    rw [h₁, Pi.smul_apply, h₂, Pi.neg_apply, h₃]
    simp
  have box := convex_measure_eq_lem_5226 h_measurable_hyp_40 (by fun_prop) eg 1
  rw [one_smul, C.convex_measure_eq_lem_2470, artin_galois_le_lem_2984] at box
  exact .convex_measure_ne_zero_lem_122 (box.trans (law (fun _ => -c) _))

end PlacedTensorLiouville.MatrixLinearNs1650
