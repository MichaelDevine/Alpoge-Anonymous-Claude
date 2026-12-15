import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

namespace CoreArithmeticNs194

def matrixMatrixDetDef (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) : (Fin ρ → Ω) ≃ₗ[Ω] (Fin ρ → Ω) :=
  { Matrix.vecMulLinear m with
    invFun := (· ᵥ* m⁻¹)
    left_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)]
    right_inv := fun v => by
      simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)] }

theorem matrix_linear_eq_of_matrix_det_lem_46 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    matrixMatrixDetDef m hm v = v ᵥ* m := rfl

theorem matrix_linear_eq_of_matrix_det_lem_118 (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (v : Fin ρ → Ω) :
    (matrixMatrixDetDef m hm).symm v = v ᵥ* m⁻¹ := rfl

theorem matrix_linear_eq_of_matrix_lem_350 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (MatrixLinearBaseNs Ω F ρ)) :
    mvpoly_poly_ideal_mem_lem_34 (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) = mvpoly_poly_ideal_mem_lem_34 d := by
  funext V; simp [mvpoly_poly_ideal_mem_lem_34, Finset.sup_image, Function.comp_def, MatrixLinearBaseNs.complex_analytic_eq_lem_4]

theorem matrix_linear_eq_of_matrix_lem_1288 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (MatrixLinearBaseNs Ω F ρ)) :
    sumDef_8 (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) = sumDef_8 d := by
  funext V; simp [sumDef_8, Finset.sup_image, Function.comp_def, MatrixLinearBaseNs.complex_analytic_eq_lem_4]

theorem matrix_linear_eq_of_matrix_lem_486 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (MatrixLinearBaseNs Ω F ρ)) :
    sum_eq_lem_1098 (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) = (sum_eq_lem_1098 d).image (· ᵥ* m) := by
  simp [sum_eq_lem_1098, Finset.image_image, Function.comp_def, MatrixLinearBaseNs.complex_analytic_eq_lem_4]

theorem matrix_linear_eq_of_matrix_lem_1042 (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (MatrixLinearBaseNs Ω F ρ)) :
    subsetLogPrice (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) = (subsetLogPrice d).image fun g => (g.1 ᵥ* m.map (algebraMap Ω F), g.2) := by
  simp [subsetLogPrice, Finset.image_image, Function.comp_def, MatrixLinearBaseNs.complex_analytic_eq_lem_4]

theorem matrix_linear_eq_of_matrix_det_lem_146 (b : Valuation Ω ℝ≥0) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (d : Finset (MatrixLinearBaseNs Ω F ρ)) : core_arithmetic_mem_lem_4 b (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) = (· ᵥ* m) '' core_arithmetic_mem_lem_4 b d := by
  have hs : Submodule.span b.integer (sum_eq_lem_1098 (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) : Set (Fin ρ → Ω)) =
      (Submodule.span b.integer (sum_eq_lem_1098 d : Set (Fin ρ → Ω))).map
        (((matrixMatrixDetDef m hm).restrictScalars b.integer : (Fin ρ → Ω) ≃ₗ[b.integer] (Fin ρ → Ω)) :
          (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω)) := by
    rw [← Submodule.span_image, matrix_linear_eq_of_matrix_lem_486, Finset.coe_image]; rfl
  ext v
  simp only [core_arithmetic_mem_lem_4, Set.mem_ofPred_eq, Set.mem_image, Finset.forall_mem_image, hs, Submodule.mem_map_equiv]
  constructor
  · intro h
    refine ⟨v ᵥ* m⁻¹, fun i hi => ?_, ?_⟩
    · simpa [MatrixLinearBaseNs.complex_analytic_eq_lem_4, LinearEquiv.restrictScalars_symm_apply, matrix_linear_eq_of_matrix_det_lem_118, Matrix.smul_vecMul]
        using h hi
    · simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm)]
  · rintro ⟨w, hw, rfl⟩ i hi
    simpa [MatrixLinearBaseNs.complex_analytic_eq_lem_4, matrix_linear_eq_of_matrix_det_lem_118, Matrix.smul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hm)] using hw i hi

theorem sum_eq_of_matrix_lem_256 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (V : ValuationSubring F) :
    (E.complex_analytic_eq_lem_4 m).complexAnalyticDef_2 V ᵥ* m.map (algebraMap Ω F) = E.complexAnalyticDef_2 V := by
  by_cases hx : E.X.x ∈ V
  · have h1 : (E.complex_analytic_eq_lem_4 m).complexAnalyticDef_2 V = 0 := funext fun j => by simp [Ext.complexAnalyticDef_2, Ext.complex_analytic_eq_lem_4, hx]
    have h2 : E.complexAnalyticDef_2 V = 0 := funext fun j => by simp [Ext.complexAnalyticDef_2, hx]
    rw [h1, h2, Matrix.zero_vecMul]
  · have h1 : (E.complex_analytic_eq_lem_4 m).complexAnalyticDef_2 V = E.h ᵥ* m⁻¹.map (algebraMap Ω F) := funext fun j => by simp [Ext.complexAnalyticDef_2, Ext.complex_analytic_eq_lem_4, hx]
    have h2 : E.complexAnalyticDef_2 V = E.h := funext fun j => by simp [Ext.complexAnalyticDef_2, hx]
    rw [h1, h2, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hm),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]

theorem matrix_linear_prop_of_matrix_det_lem_66 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0) (n : ℕ)
    (d : Finset (MatrixLinearBaseNs Ω F ρ)) (h : ConvexMeasureNs1540 (E.complex_analytic_eq_lem_4 m) n d) : ConvexMeasureNs1540 E n (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) := by
  obtain ⟨⟨⟨i, hi, hc⟩, h_mem_hyp_2074⟩, h_step_hyp_7254⟩ := h
  refine ⟨⟨⟨MatrixLinearBaseNs.complex_analytic_eq_lem_4 m i, Finset.mem_image_of_mem _ hi, hc⟩, ?_⟩, fun V hV => ?_⟩
  · have e : ((· ᵥ* m) '' (sum_eq_lem_1098 d : Set (Fin ρ → Ω))) =
        ((matrixMatrixDetDef m hm : (Fin ρ → Ω) →ₗ[Ω] (Fin ρ → Ω)) '' (sum_eq_lem_1098 d : Set (Fin ρ → Ω))) := rfl
    rw [matrix_linear_eq_of_matrix_lem_486, Finset.coe_image, e, Submodule.span_image, h_mem_hyp_2074, Submodule.map_top, LinearEquiv.range]
  obtain ⟨h1, h2, h3⟩ := h_step_hyp_7254 V hV
  refine ⟨by rw [matrix_linear_eq_of_matrix_lem_350]; exact h1, by rw [matrix_linear_eq_of_matrix_lem_1288]; exact h2, ?_⟩
  rw [Finset.forall_mem_image]
  intro i hi j
  rw [matrix_linear_eq_of_matrix_lem_350]
  have hw : ∀ k, V.valuation (i.g.1 k - i.g.2 * (E.complex_analytic_eq_lem_4 m).complexAnalyticDef_2 V k) ≤ mvpoly_poly_ideal_mem_lem_34 d V := h3 i hi
  have key : (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m i).g.1 j - (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m i).g.2 * E.complexAnalyticDef_2 V j =
      ∑ k, (i.g.1 k - i.g.2 * (E.complex_analytic_eq_lem_4 m).complexAnalyticDef_2 V k) * algebraMap Ω F (m k j) := by
    rw [← sum_eq_of_matrix_lem_256 E m hm V]
    simp only [MatrixLinearBaseNs.complex_analytic_eq_lem_4, Matrix.vecMul, dotProduct, Matrix.map_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]
  calc _ ≤ mvpoly_poly_ideal_mem_lem_34 d V * 1 := mul_le_mul' (hw k) ((V.valuation_le_one_iff _).2 (hV _))
    _ = mvpoly_poly_ideal_mem_lem_34 d V := mul_one _

theorem matrix_linear_eq_of_matrix_lem_906 (κ : Fin ρ → Ω) (m : Matrix (Fin ρ) (Fin ρ) Ω) (g : IsMultiplicativeSpectrumPoint F ρ) :
    rho κ (g.1 ᵥ* m.map (algebraMap Ω F), g.2) = rho (m *ᵥ κ) g := by
  simp only [rho, Prod.mk.injEq, and_true]
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Algebra.smul_def, map_mul]
  ring

theorem matrix_linear_eq_of_matrix_lem_1012 (m : Matrix (Fin ρ) (Fin ρ) Ω) (E P : Set (Fin ρ → Ω)) (G : Set (IsMultiplicativeSpectrumPoint F ρ))
    (V : ValuationSubring F) (u x σ : F) (h : WittSubspaceNs8 E P G V u x σ) :
    WittSubspaceNs8 ((· ᵥ* m) '' E) ((· ᵥ* m) '' P)
      ((fun g : IsMultiplicativeSpectrumPoint F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G) V u x σ := by
  obtain ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, hw⟩ := h
  let T₀ : IsMultiplicativeSpectrumPoint F ρ →ₗ[F] IsMultiplicativeSpectrumPoint F ρ := (Matrix.vecMulLinear (m.map (algebraMap Ω F))).prodMap LinearMap.id
  let T : IsMultiplicativeSpectrumPoint F ρ →ₗ[V] IsMultiplicativeSpectrumPoint F ρ := T₀.restrictScalars V
  have hT : ∀ (w : Fin ρ → F) (σ : F), T (w, σ) = (w ᵥ* m.map (algebraMap Ω F), σ) := fun _ _ => rfl
  have h_step_hyp_98 : ∀ (u : F) (g : IsMultiplicativeSpectrumPoint F ρ), T (u • g) = u • T g := fun u g => T₀.map_smul u g
  have mvpoly_poly_ideal_exists_lem_42 : ∀ e : Fin ρ → Ω, T (up F e) = up F (e ᵥ* m) := by
    intro e
    rw [up, hT]
    simp only [up, Prod.mk.injEq, and_true]
    funext j
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
  refine ⟨(c • p₀) ᵥ* m, Set.mem_image_of_mem _ hp,
    ⟨c, p₀ ᵥ* m, Set.mem_image_of_mem _ hp₀, Matrix.smul_vecMul _ _ _⟩, w ᵥ* m.map (algebraMap Ω F), ?_⟩
  have e1 : (fun g : IsMultiplicativeSpectrumPoint F ρ => (g.1 ᵥ* m.map (algebraMap Ω F), g.2)) '' G = T '' G := rfl
  have e2 : T '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c • p₀), (w, σ)}) =
      (fun e => u • up F e) '' ((· ᵥ* m) '' E) ∪
        {(u / x) • up F ((c • p₀) ᵥ* m), (w ᵥ* m.map (algebraMap Ω F), σ)} := by
    rw [Set.image_union, Set.image_insert_eq, Set.image_singleton, Set.image_image, Set.image_image, h_step_hyp_98, mvpoly_poly_ideal_exists_lem_42, hT]
    congr 1
    exact Set.image_congr fun e _ => by rw [h_step_hyp_98, mvpoly_poly_ideal_exists_lem_42]
  rw [e1, Submodule.span_image, hw, ← Submodule.span_image, e2]

theorem combinatorics_graph_iff_lem_206 (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (MatrixLinearBaseNs Ω F ρ)) (V : ValuationSubring F) (h : ConvexMeasureNs1206 t (E.complex_analytic_eq_lem_4 m) b d V) :
    ConvexMeasureNs1206 t E b (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, artin_galois_eq_lem_9628, hxV, hS, heq⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [matrix_linear_eq_of_matrix_lem_350]; exact artin_galois_eq_lem_9628, hxV, ?_, heq⟩
  rw [matrix_linear_eq_of_matrix_det_lem_146 b m hm, matrix_linear_eq_of_matrix_lem_486, matrix_linear_eq_of_matrix_lem_1042]
  simp only [Finset.coe_image]
  exact matrix_linear_eq_of_matrix_lem_1012 m _ _ _ V u x σ hS

theorem matrix_linear_prop_of_matrix_lem_26 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (d : Finset (MatrixLinearBaseNs Ω F ρ))
    (V : ValuationSubring F) (h : IsSubmoduleAbsExistsPred42 (E.complex_analytic_eq_lem_4 m) d V) : IsSubmoduleAbsExistsPred42 E (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) V := by
  rw [IsSubmoduleAbsExistsPred42, Finset.forall_mem_image]
  intro i hi
  have e : rho E.κ (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m i).g = rho (E.complex_analytic_eq_lem_4 m).κ i.g := matrix_linear_eq_of_matrix_lem_906 E.κ m i.g
  rw [e]
  refine Submodule.span_mono ?_ (h i hi)
  rintro ω ⟨i', hi', i'', hi'', rfl⟩
  exact ⟨MatrixLinearBaseNs.complex_analytic_eq_lem_4 m i', Finset.mem_image_of_mem _ hi', MatrixLinearBaseNs.complex_analytic_eq_lem_4 m i'', Finset.mem_image_of_mem _ hi'', rfl⟩

theorem matrix_linear_le_of_matrix_det_lem_28 (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (MatrixLinearBaseNs Ω F ρ))
    (h : ∃ c : L, ∀ v ∈ core_arithmetic_mem_lem_4 b d, b ((E.complex_analytic_eq_lem_4 m).κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) :
    ∃ c : L, ∀ v ∈ core_arithmetic_mem_lem_4 b (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)), b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [matrix_linear_eq_of_matrix_det_lem_146 b m hm]
  rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
  have e : E.κ ⬝ᵥ (v ᵥ* m) = (E.complex_analytic_eq_lem_4 m).κ ⬝ᵥ v := by
    show E.κ ⬝ᵥ (v ᵥ* m) = (m *ᵥ E.κ) ⬝ᵥ v
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
    exact dotProduct_comm _ _
  rw [e]
  exact hc v core_arithmetic_eq_lem_15176

theorem det_ne_zero_of_submodule_lem_2 (O : Subring Ω) (mm m' : Matrix (Fin ρ) (Fin ρ) Ω)
    (h : ∀ j, m' j ∈ Submodule.span O (Set.range mm)) (h' : m'.det ≠ 0) : mm.det ≠ 0 := by
  have hc : ∀ j, ∃ c : Fin ρ → Ω, ∑ k, c k • mm k = m' j := by
    intro j
    have hj : m' j ∈ Submodule.span Ω (Set.range mm) :=
      (Submodule.span_le (p := (Submodule.span Ω (Set.range mm)).restrictScalars O)).2
        Submodule.subset_span (h j)
    exact (Submodule.mem_span_range_iff_exists_fun _).1 hj
  choose C hC using hc
  have e : m' = Matrix.of C * mm := by
    ext j k
    rw [← hC j]
    simp [Matrix.mul_apply, Finset.sum_apply]
  intro h0
  apply h'
  rw [e, Matrix.det_mul, h0, mul_zero]

theorem artin_galois_le_lem_1172 (b : Valuation Ω ℝ≥0) {x c : Ω} (hx : x ≠ 0) (hc : c ≠ 0) :
    matrixLinearDef_900 (b (x * c)) = matrixLinearDef_900 (b x) + matrixLinearDef_900 (b c) := by
  simp only [matrixLinearDef_900, map_mul, NNReal.coe_mul]
  rw [Real.log_mul (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hx))
    (NNReal.coe_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc))]
  ring

theorem matrix_linear_prop_of_matrix_det_lem_10 (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (hm : m.det ≠ 0)
    (b : Valuation Ω ℝ≥0) (d : Finset (MatrixLinearBaseNs Ω F ρ)) (z y : ℝ) (h : IsSubmoduleMatrixDetExistsPred4 (E.complex_analytic_eq_lem_4 m) b d z y) :
    IsSubmoduleMatrixDetExistsPred4 E b (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) z y := by
  obtain ⟨mm, m', h1, h2, h3, h4⟩ := h
  have hmm : mm.det ≠ 0 := det_ne_zero_of_submodule_lem_2 b.integer mm m' (fun j => h1 _ (h2 j).1) h3
  let f : (Fin ρ → Ω) →ₗ[b.integer] (Fin ρ → Ω) := (Matrix.vecMulLinear m).restrictScalars b.integer
  refine ⟨mm * m, m' * m, ?_, fun j => ⟨?_, fun a => ?_⟩, ?_, ?_⟩
  · rw [matrix_linear_eq_of_matrix_det_lem_146 b m hm]
    rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    have hr : Set.range (fun j => (mm * m) j) = f '' Set.range mm := by
      ext v
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨mm j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
    rw [hr, Submodule.span_image]
    exact Submodule.mem_map_of_mem (h1 v core_arithmetic_eq_lem_15176)
  · rw [matrix_linear_eq_of_matrix_det_lem_146 b m hm]
    exact ⟨m' j, (h2 j).1, rfl⟩
  · have e : E.Ξ *ᵥ (m' * m) j = (E.complex_analytic_eq_lem_4 m).Ξ *ᵥ m' j := by
      show E.Ξ *ᵥ (m' j ᵥ* m) = (E.Ξ * mᵀ) *ᵥ m' j
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
    rw [e]
    exact (h2 j).2 a
  · rw [Matrix.det_mul]
    exact mul_ne_zero h3 hm
  · rw [Matrix.det_mul, Matrix.det_mul, artin_galois_le_lem_1172 b h3 hm, artin_galois_le_lem_1172 b hmm hm]
    linarith

theorem matrix_linear_prop_of_matrix_lem_256 (t : Ω) (E : Ext Ω F ρ r) (m : Matrix (Fin ρ) (Fin ρ) Ω) (n : ℕ) (b : Valuation Ω ℝ≥0)
    (d : Finset (MatrixLinearBaseNs Ω F ρ)) (μ : Place Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ)
    (h : Count2 t (E.complex_analytic_eq_lem_4 m) n b d μ 𝒱 z) : Count2 t E n b (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) μ 𝒱 z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · unfold IsValIffPred2
    rw [matrix_linear_eq_of_matrix_lem_350, matrix_linear_eq_of_matrix_lem_1288]
    exact h2
  · rw [matrix_linear_eq_of_matrix_lem_1288]
    exact h3
  · rw [matrix_linear_eq_of_matrix_lem_350]
    exact h4

end CoreArithmeticNs194

open CoreArithmeticNs194 in
theorem artin_galois_eq_lem_4336 : IsMatrixLinearEqPred1400 := by
  intro _ L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE m hm n b d y hG
  obtain ⟨⟨hadm, h_step_hyp_23306, diff_on_diff_exists_lem_8, h_finrank_log_le_hyp_2⟩, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨⟨matrix_linear_prop_of_matrix_det_lem_66 E m hm n d hadm, fun V hV => combinatorics_graph_iff_lem_206 t E m hm b.1 d V (h_step_hyp_23306 V hV),
    fun V hV => matrix_linear_prop_of_matrix_lem_26 E m d V (diff_on_diff_exists_lem_8 V hV), matrix_linear_le_of_matrix_det_lem_28 t E m hm b.1 d h_finrank_log_le_hyp_2⟩,
    z, μ, 𝒱, matrix_linear_prop_of_matrix_det_lem_10 E m hm b.1 d z y hP, matrix_linear_prop_of_matrix_lem_256 t E m n b.1 d μ 𝒱 z hC⟩

end Arithmetic2.Parshin.ArtinGaloisNs2
