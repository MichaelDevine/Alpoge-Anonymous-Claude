import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical Matrix

private noncomputable def infPlaceDef_44 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun v ↦ if v = w₀ then 1 else 2 / (v.mult : ℝ)

private noncomputable def infPlaceDef_12 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 0 else (u.mult : ℝ) / ((w₀ : InfinitePlace K).mult : ℝ)

private noncomputable def absDef_32 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 1 else 0

private noncomputable def infPlaceMatrixDef_8 (K : Type*) [Field K] [NumberField K] :
    Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  (1 + Matrix.replicateCol Unit (fun u ↦ 1 - absDef_32 K u) *
      Matrix.replicateRow Unit (fun u ↦ absDef_32 K u + infPlaceDef_12 K u)) *
    ((1 + Matrix.replicateCol Unit (fun u ↦ -absDef_32 K u) * Matrix.replicateRow Unit (infPlaceDef_12 K)) *
      Matrix.diagonal (infPlaceDef_44 K))

private theorem matrix_eq_lem_2500 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u r x : ι → ℝ) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit r) *ᵥ x =
      fun i ↦ x i + u i * (r ⬝ᵥ x) := by
  funext i
  simp [Matrix.add_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc,
    add_mul, Finset.sum_add_distrib, Matrix.one_apply]

private theorem inf_place_ne_of_sum_lem (x : InfinitePlace K → ℝ) :
    infPlaceDef_12 K ⬝ᵥ (fun u ↦ infPlaceDef_44 K u * x u) =
      2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.mul_sum]
  simp only [infPlaceDef_12, infPlaceDef_44, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [w.2, ↓reduceIte]
  have h1 : ((w : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have h2 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  field_simp

private theorem inf_place_eq_zero_lem_2 : infPlaceDef_12 K ⬝ᵥ absDef_32 K = 0 := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [infPlaceDef_12, absDef_32, ↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, mul_zero]

private theorem inf_place_eq_lem_4 (y : InfinitePlace K → ℝ) : absDef_32 K ⬝ᵥ y = y w₀ := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [absDef_32, ↓reduceIte, one_mul]
  rw [Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, zero_mul], add_zero]

private theorem convex_measure_eq_of_inf_place_lem_6 (x : InfinitePlace K → ℝ) (v : InfinitePlace K) :
    (infPlaceMatrixDef_8 K *ᵥ x) v = x w₀ + infPlaceSumInfPlaceDef (fun w ↦ x w.1) v := by
  have matrix_linear_eq_lem_5466 : Matrix.diagonal (infPlaceDef_44 K) *ᵥ x = fun u ↦ infPlaceDef_44 K u * x u :=
    funext fun u ↦ Matrix.mulVec_diagonal _ _ _
  rw [infPlaceMatrixDef_8, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matrix_linear_eq_lem_5466,
    matrix_eq_lem_2500, matrix_eq_lem_2500]
  have hb : (fun i ↦ infPlaceDef_44 K i * x i + -absDef_32 K i * (infPlaceDef_12 K ⬝ᵥ fun u ↦ infPlaceDef_44 K u * x u)) =
      (fun u ↦ infPlaceDef_44 K u * x u) + (-(infPlaceDef_12 K ⬝ᵥ fun u ↦ infPlaceDef_44 K u * x u)) • absDef_32 K := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : (fun u ↦ absDef_32 K u + infPlaceDef_12 K u) = absDef_32 K + infPlaceDef_12 K := rfl
  rw [hb, hd, add_dotProduct, inf_place_eq_lem_4, dotProduct_add, dotProduct_smul, inf_place_eq_zero_lem_2, inf_place_ne_of_sum_lem x]
  by_cases core_arithmetic_eq_lem_15176 : v = w₀
  · subst core_arithmetic_eq_lem_15176
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, absDef_32, infPlaceDef_44, infPlaceSumInfPlaceDef, ↓reduceIte, ↓reduceDIte]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, absDef_32, infPlaceDef_44, infPlaceSumInfPlaceDef, core_arithmetic_eq_lem_15176, ↓reduceIte,
      ↓reduceDIte]
    ring


private theorem finrank_det_eq_lem : (infPlaceMatrixDef_8 K).det =
    (Module.finrank ℚ K : ℝ) * 2 ^ rank K / 2 ^ nrComplexPlaces K := by
  have hm0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hn : (Module.finrank ℚ K : ℝ) = ((w₀ : InfinitePlace K).mult : ℝ) +
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← sum_mult_eq, Nat.cast_sum,
      Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀]
  have hp : (2 : ℝ) ^ nrComplexPlaces K = ((w₀ : InfinitePlace K).mult : ℝ) *
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀,
      prod_eq_prod_mul_prod]
    simp [nrComplexPlaces]
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    rw [rank, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hP : ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ mult_coe_ne_zero
  have h1 : (fun u ↦ absDef_32 K u + infPlaceDef_12 K u) ⬝ᵥ (fun u ↦ 1 - absDef_32 K u) =
      (∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ)) /
        ((w₀ : InfinitePlace K).mult : ℝ) := by
    rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.sum_div]
    simp only [absDef_32, infPlaceDef_12, ↓reduceIte, sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [w.2, ↓reduceIte, zero_add, sub_zero, mul_one]
  have h2 : infPlaceDef_12 K ⬝ᵥ (fun u ↦ -absDef_32 K u) = 0 := by
    rw [show (fun u ↦ -absDef_32 K u) = -absDef_32 K from rfl, dotProduct_neg, inf_place_eq_zero_lem_2, neg_zero]
  have h3 : ∏ v, infPlaceDef_44 K v = 2 ^ rank K /
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ : InfinitePlace K)]
    have : ∀ w : {w : InfinitePlace K // w ≠ w₀}, infPlaceDef_44 K w = 2 / ((w : InfinitePlace K).mult : ℝ) :=
      fun w ↦ by simp only [infPlaceDef_44, w.2, ↓reduceIte]
    rw [Finset.prod_congr rfl fun w _ ↦ this w]
    simp only [infPlaceDef_44, ↓reduceIte, one_mul]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard]
  rw [infPlaceMatrixDef_8, Matrix.det_mul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Matrix.det_diagonal, h1, h2, h3, hn, hp]
  field_simp
  ring

private theorem det_lt_lem_16 : 0 < (infPlaceMatrixDef_8 K).det := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [finrank_det_eq_lem]
  positivity

private noncomputable def infPlaceDef_18 (K : Type*) [Field K] [NumberField K] :
    (ℝ × logSpace K) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm.prodCongr
    (MeasurableEquiv.refl (logSpace K))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (· = w₀)).symm

private theorem inf_place_measurable_ne_lem : MeasurePreserving (infPlaceDef_18 K) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map ⇑(MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm id)
      (volume : Measure (ℝ × logSpace K))
      ((Measure.pi fun _ : {w : InfinitePlace K // w = w₀} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w ≠ w₀} ↦ (volume : Measure ℝ))) := by
    rw [Measure.volume_eq_prod, ← volume_pi, ← volume_pi]
    exact (volume_preserving_funUnique _ ℝ).symm.prod (MeasurePreserving.id volume)
  have h2 := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) (· = w₀)).symm
  refine h2.comp ?_
  convert h1
  funext p
  rfl

private theorem inf_place_ne_lem_2 (p : ℝ × logSpace K) : infPlaceDef_18 K p w₀ = p.1 := by
  simp [infPlaceDef_18]
  rfl

private theorem inf_place_ne_lem (p : ℝ × logSpace K) :
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ infPlaceDef_18 K p w.1) = p.2 := by
  funext w
  simp [infPlaceDef_18, w.2]
  rfl

private noncomputable def infPlaceDef_48 (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) :=
  Matrix.toLin' (infPlaceMatrixDef_8 K)

private theorem inf_place_det_ne_zero_lem : LinearMap.det (infPlaceDef_48 K) ≠ 0 := by
  rw [infPlaceDef_48, LinearMap.det_toLin']
  exact det_lt_lem_16.ne'

private noncomputable def infPlaceDef (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((infPlaceDef_48 K).equivOfDetNeZero inf_place_det_ne_zero_lem).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem convex_measure_eq_of_inf_place_lem_2 (x : InfinitePlace K → ℝ) : infPlaceDef K x = infPlaceMatrixDef_8 K *ᵥ x := rfl

private theorem core_arithmetic_eq_of_matrix_lem_6 (p : ℝ × logSpace K) :
    (fun v ↦ p.1 + infPlaceSumInfPlaceDef p.2 v) = infPlaceDef K (infPlaceDef_18 K p) := by
  funext v
  rw [convex_measure_eq_of_inf_place_lem_2, convex_measure_eq_of_inf_place_lem_6, inf_place_ne_lem_2, inf_place_ne_lem]

private theorem finrank_eq_lem_326 : Measure.map (infPlaceDef K) volume =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace K → ℝ)) (inf_place_det_ne_zero_lem (K := K))
  have hpos := det_lt_lem_16 (K := K)
  rw [show ⇑(infPlaceDef K) = ⇑(infPlaceDef_48 K) from rfl, this, infPlaceDef_48, LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr hpos), finrank_det_eq_lem, inv_div]

theorem finrank_integral_eq_of_inf_place_lem (h : (InfinitePlace K → ℝ) → ℂ) :
    ∫ p : ℝ × logSpace K, h (fun v ↦ p.1 + infPlaceSumInfPlaceDef p.2 v) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K) : ℝ) : ℂ) * ∫ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + infPlaceSumInfPlaceDef p.2 v)) =
      fun p ↦ h (infPlaceDef K (infPlaceDef_18 K p)) := funext fun p ↦ by rw [core_arithmetic_eq_of_matrix_lem_6]
  rw [hf, inf_place_measurable_ne_lem.integral_comp' (fun x ↦ h (infPlaceDef K x)),
    ← integral_map_equiv (infPlaceDef K) h, finrank_eq_lem_326, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

theorem integrable_iff_of_inf_place_lem (h : (InfinitePlace K → ℝ) → ℂ) :
    Integrable (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + infPlaceSumInfPlaceDef p.2 v)) ↔ Integrable h := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + infPlaceSumInfPlaceDef p.2 v)) =
      (h ∘ infPlaceDef K) ∘ infPlaceDef_18 K := funext fun p ↦ by rw [Function.comp_apply, Function.comp_apply, core_arithmetic_eq_of_matrix_lem_6]
  have hc0 : ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hf, inf_place_measurable_ne_lem.integrable_comp_emb (infPlaceDef_18 K).measurableEmbedding,
    ← integrable_map_equiv (infPlaceDef K) h, finrank_eq_lem_326, integrable_smul_measure hc0 ENNReal.ofReal_ne_top]

theorem finrank_integral_eq_of_inf_place_measurable_lem (h : (InfinitePlace K → ℝ) → ENNReal) (hh : Measurable h) :
    ∫⁻ p : ℝ × logSpace K, h (fun v ↦ p.1 + infPlaceSumInfPlaceDef p.2 v) =
      ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) * ∫⁻ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + infPlaceSumInfPlaceDef p.2 v)) =
      fun p ↦ h (infPlaceDef K (infPlaceDef_18 K p)) := funext fun p ↦ by rw [core_arithmetic_eq_of_matrix_lem_6]
  rw [hf, inf_place_measurable_ne_lem.lintegral_comp_emb (infPlaceDef_18 K).measurableEmbedding
      (fun x ↦ h (infPlaceDef K x)),
    ← lintegral_map_equiv h (infPlaceDef K), finrank_eq_lem_326, lintegral_smul_measure, smul_eq_mul]

end ZetaLSeriesNs44

end Deduction
