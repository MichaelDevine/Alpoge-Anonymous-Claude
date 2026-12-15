import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ} {m : Type} [Fintype m] {U : MatrixLinearNs1134 g m} {f : complexAnalyticDef_106 g → m} {𝓜 : Subalgebra ℂ (complexAnalyticDef_90 g → ℂ)}

theorem ComplexAnalyticNs168.field (h : ComplexAnalyticNs168 U f 𝓜) {X : complexAnalyticDef_90 g → complexAnalyticDef_90 g} (hX : ∀ q, (fun v => X v q) ∈ 𝓜) {φ : complexAnalyticDef_90 g → ℂ}
    (hφ : φ ∈ 𝓜) : (fun v => fderiv ℂ φ v (X v)) ∈ 𝓜 := by
  have : (fun v => fderiv ℂ φ v (X v)) = fun v => ∑ q, X v q * fderiv ℂ φ v (Pi.single q 1) := by
    funext v
    conv_lhs => rw [pi_eq_sum_univ' (X v)]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [this]
  exact sum_mem_lem_2140 _ fun q => 𝓜.mul_mem (hX q) (h.deriv_sum_eq_of_coeff_lem φ hφ _)

theorem deriv_eq_of_matrix_lem_6 (complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred162) {k l n : Type} [Fintype k] {F : complexAnalyticDef_90 g → Matrix k n ℂ} {F' : complexAnalyticDef_90 g → Matrix l n ℂ}
    (hF : IsAnalyticMatrixMatrixEqPred ℂ F U.Ω) (hF' : IsAnalyticMatrixMatrixEqPred ℂ F' U.Ω) {γ : IsMultiplicativeSpectrumPoint g} (hγ : γ ∈ U.Γ) (A : Matrix l k ℂ)
    (h : ∀ v ∈ U.Ω, F' (complexAnalyticDef_36 γ v) = A * F v) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ U.Ω) (z : complexAnalyticDef_90 g) :
    convexMeasureDef_96 ℂ F' (complexAnalyticDef_36 γ v) (fderiv ℂ (complexAnalyticDef_36 γ) v z) = A * convexMeasureDef_96 ℂ F v z := by
  rw [← deriv_eq_of_diff_matrix_lem_4 (fun i j => (hF' i j _ (U.schemes_curves_eq_lem_248 γ hγ v core_arithmetic_eq_lem_15176).1).differentiableAt)
    ((complex_analytic_mem_lem_50 g v).2 γ (U.schemes_curves_eq_lem_3268 γ hγ v core_arithmetic_eq_lem_15176)).1.differentiableAt,
    complex_analytic_eq_of_matrix_lem_34 (Filter.mem_of_superset (U.isOpen.mem_nhds core_arithmetic_eq_lem_15176) h), matrix_linear_eq_of_matrix_lem_930 _ fun i j => hF i j v core_arithmetic_eq_lem_15176]

theorem complex_analytic_exists_lem_120 : IsComplexAnalyticEqPred88 := by
  intro _ _ complex_analytic_mem_lem_50 h_step_hyp_62000 g m _ U f 𝓜 hM v1 hv1 W ι n hn hW hι hd h_le_hyp_10096 h_step_hyp_28838
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let W' : complexAnalyticDef_90 g → ArtinGaloisNs1088 g := fun v => (ι v * (W v).det ^ n) • (W v).adjugate
  have hW' : MatrixLinearNs382 𝓜 W' := (MatrixLinearNs382.matrix_linear_eventually_lem_2 hW).smul (𝓜.mul_mem hι (𝓜.pow_mem (MatrixLinearNs382.det hW) n))
  have h_step_hyp_848 : ∀ v, W' v * W v = (ι v * (W v).det ^ (n + 1)) • (1 : ArtinGaloisNs1088 g) := fun v => by
    simp only [W', Matrix.smul_mul, adjugate_mul, smul_smul]
    rw [pow_succ, mul_assoc]
  let L : complexAnalyticDef_90 g → complexAnalyticDef_90 g →ₗ[ℂ] complexAnalyticDef_90 g := fun v =>
    matrixLinearDef_594 ∘ₗ LinearMap.mulRight ℂ (W' v) ∘ₗ LinearMap.mulLeft ℂ (W' v)ᵀ ∘ₗ matrixLinearDef_920
  have hL : ∀ v z, sym (L v z) = (W' v)ᵀ * sym z * W' v := fun v z =>
    matrix_eq_lem_2478 (A := (W' v)ᵀ * sym z * W' v) (by simp only [transpose_mul, matrix_linear_eq_lem_8988, transpose_transpose, Matrix.mul_assoc])
  let X : complexAnalyticDef_106 g → complexAnalyticDef_90 g → complexAnalyticDef_90 g := fun p v => L v (Pi.single p 1)
  have hX : ∀ p q, (fun v => X p v q) ∈ 𝓜 := fun p q =>
    ((hW'.mvpoly_poly_eq_lem_4.mul (MatrixLinearNs382.const (sym (Pi.single p 1)))).mul hW') q.1.1 q.1.2
  have hsym : MatrixLinearNs382 𝓜 (sym (g := g)) := fun i j => by
    simp only [matrix_linear_lt_lem_346]
    exact (hM.co _).1
  let ArtinGaloisNs444 : complexAnalyticDef_90 g → Matrix (PolynomialRingsNs1822 g) (Fin g) ℂ := fun v => fromRows (sym v * W v) (W v)
  have h_step_hyp_48220 : MatrixLinearNs382 𝓜 ArtinGaloisNs444 := by
    rintro (i | i) j
    exacts [hsym.mul hW i j, hW i j]
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (complexAnalyticDef_36 γ) v (X p v) = X p (complexAnalyticDef_36 γ v) := by
    intro γ hγ v core_arithmetic_eq_lem_15176 p
    obtain ⟨ε, hε, hl⟩ := h_step_hyp_28838 γ hγ
    obtain ⟨h1, h2⟩ := hl v core_arithmetic_eq_lem_15176
    have hj := U.schemes_curves_eq_lem_3268 γ hγ v core_arithmetic_eq_lem_15176
    set j := den γ.1 (sym v) with h_lt_hyp_170
    have h3 : W' (complexAnalyticDef_36 γ v) * j = (ε ^ (g * n + (g - 1))) • W' v := by
      simp only [W']
      rw [h1, adjugate_smul, adjugate_mul_distrib, det_smul, det_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, smul_smul, ← h2,
        Fintype.card_fin]
      congr 1
      ring
    have h4 : jᵀ * sym (X p (complexAnalyticDef_36 γ v)) * j = sym (X p v) := by
      rw [hL, hL]
      calc _ = (W' (complexAnalyticDef_36 γ v) * j)ᵀ * sym (Pi.single p 1) * (W' (complexAnalyticDef_36 γ v) * j) := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [h3, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, ← sq,
              hε, one_pow, one_smul]
    have h5 := h_step_hyp_62000 g γ v (X p v) hj
    rw [← h4] at h5
    have hu : IsUnit j := (isUnit_iff_isUnit_det j).2 hj.isUnit
    have hu' : IsUnit jᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hj.isUnit)
    exact matrix_linear_eq_lem_5826 (hu'.mul_left_cancel (hu.mul_right_cancel h5))
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero h_le_hyp_10096 (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (h_step_hyp_848 v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  refine ⟨X, fun v => fromCols (of fun i a => convexMeasureDef_96 ℂ ArtinGaloisNs444 v (X ⟨(a, a), le_rfl⟩ v) i a) (ArtinGaloisNs444 v), hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl, ?_, ?_⟩
  · rintro i (a | a)
    exacts [hM.field (hX _) (h_step_hyp_48220 i a), h_step_hyp_48220 i a]
  · obtain ⟨ε, hε, hl⟩ := h_step_hyp_28838 γ hγ
    have h1 : ∀ v ∈ U.Ω, ArtinGaloisNs444 (complexAnalyticDef_36 γ v) = (ε • complexAnalyticDef_30 ℂ γ) * ArtinGaloisNs444 v := fun v core_arithmetic_eq_lem_15176 => by
      have h2 : ∀ y, ArtinGaloisNs444 y = fromRows (sym y) (1 : ArtinGaloisNs1088 g) * W y := fun y => by
        rw [fromRows_mul, Matrix.one_mul]
      rw [h2, h2, (hl v core_arithmetic_eq_lem_15176).1, Matrix.smul_mul, ← Matrix.mul_assoc (complexAnalyticDef_30 ℂ γ),
        ((complex_analytic_mem_lem_50 g v).2 γ (U.schemes_curves_eq_lem_3268 γ hγ v core_arithmetic_eq_lem_15176)).2.2.1, Matrix.mul_smul, Matrix.mul_assoc]
    have han : IsAnalyticMatrixMatrixEqPred ℂ ArtinGaloisNs444 U.Ω := fun i j => hM.matrix_linear_eq_lem_6810 _ (h_step_hyp_48220 i j)
    refine ⟨ε, hε, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    rw [← Matrix.smul_mul, mul_fromCols, h1 v core_arithmetic_eq_lem_15176]
    congr 1
    ext i a
    rw [of_apply, ← hinv γ hγ v core_arithmetic_eq_lem_15176, deriv_eq_of_matrix_lem_6 complex_analytic_mem_lem_50 han han hγ _ h1 core_arithmetic_eq_lem_15176]
    rfl
  · have hu : IsUnit (W' v1) := (isUnit_iff_isUnit_det _).2 hd'.isUnit
    have hu' : IsUnit (W' v1)ᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hd'.isUnit)
    have := (Pi.basisFun ℂ (complexAnalyticDef_106 g)).linearIndependent.map' (L v1) (LinearMap.ker_eq_bot.2 fun z z' h => by
      have h2 := congrArg sym h
      rw [hL, hL] at h2
      exact matrix_linear_eq_lem_5826 (hu'.mul_left_cancel (hu.mul_right_cancel h2)))
    simpa [Function.comp_def] using this
  · have hG : fromCols (of fun i a => convexMeasureDef_96 ℂ ArtinGaloisNs444 v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (ArtinGaloisNs444 v1) =
        fromBlocks 1 (sym v1) 0 1 * fromBlocks ((ι v1 * (W v1).det ^ (n + 1)) • (W' v1)ᵀ) 0
          (of fun i a => convexMeasureDef_96 ℂ W v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (W v1) := by
      rw [fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
      ext (i | i) (a | a)
      · show convexMeasureDef_96 ℂ (fun v => sym v * W v) v1 (X ⟨(a, a), le_rfl⟩ v1) i a = _
        rw [matrix_linear_eq_of_matrix_lem_1342 (f := sym) (cont_lt_lem_4 analyticAt_id) (fun i j => hM.matrix_linear_eq_lem_6810 _ (hW i j) v1 hv1)]
        have h1 := deriv_eq_of_diff_lem_68 (g := g) (differentiableAt_id (x := v1)) (X ⟨(a, a), le_rfl⟩ v1)
        rw [fderiv_id] at h1
        rw [show convexMeasureDef_96 ℂ sym v1 _ = sym (X ⟨(a, a), le_rfl⟩ v1) from h1, hL, matrix_linear_eq_lem_9988, Matrix.mul_assoc,
          h_step_hyp_848, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, mul_single_apply_same,
          mul_one]
        rfl
      all_goals rfl
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem ComplexAnalyticNs22.mono {E d : Type} {D D' : Set E} {a : E → d → ℂ} {φ : E → ℂ} (h : ComplexAnalyticNs22 D a φ) (hD : D' ⊆ D) :
    ComplexAnalyticNs22 D' a φ := h.imp fun _ hP => ⟨hP.1, fun w hw => hP.2 w (hD hw)⟩

theorem complex_analytic_eq_lem_136 : IsComplexAnalyticEqPred326 := by
  intro _ complex_analytic_mem_lem_50 n0 g m _ U f 𝓜 hM v1 hv1 hch X G hF
  let x : complexAnalyticDef_90 g → complexAnalyticDef_106 g → ℂ := fun v p => U.x v (f p)
  have hx : ∀ v ∈ U.Ω, ∀ z k, fderiv ℂ x v z k = fderiv ℂ (fun y => U.x y (f k)) v z := fun v core_arithmetic_eq_lem_15176 z k => by
    rw [(hasFDerivAt_pi'.1 (analyticAt_pi_iff.2 fun p => hM.matrix_linear_eq_lem_6810 _ (hM.co p).2 v core_arithmetic_eq_lem_15176 :
      AnalyticAt ℂ x v).differentiableAt.hasFDerivAt k).fderiv]
    rfl
  let Ξ : complexAnalyticDef_90 g → Matrix (complexAnalyticDef_106 g) (complexAnalyticDef_106 g) ℂ := fun v => of fun p k => fderiv ℂ (fun y => U.x y (f k)) v (X p v)
  let N : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ := fun v => (G v)ᵀ * Matrix.J (Fin g) ℂ * G v
  let Y : complexAnalyticDef_106 g → complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ := fun p v => (G v)ᵀ * Matrix.J (Fin g) ℂ * convexMeasureDef_96 ℂ G v (X p v)
  have hG : MatrixLinearNs382 𝓜 G := hF.prop_fld_1290
  have h_step_hyp_60028 : MatrixLinearNs382 𝓜 Ξ := fun p k => hM.field (hF.matrix_linear_mem_lem_2454 p) (hM.co k).2
  have hN : MatrixLinearNs382 𝓜 N := (hG.mvpoly_poly_eq_lem_4.mul (MatrixLinearNs382.const _)).mul hG
  have hY : ∀ p, MatrixLinearNs382 𝓜 (Y p) := fun p =>
    (hG.mvpoly_poly_eq_lem_4.mul (MatrixLinearNs382.const _)).mul fun i j => hM.field (hF.matrix_linear_mem_lem_2454 p) (hG i j)
  have han : IsAnalyticMatrixMatrixEqPred ℂ G U.Ω := fun i j => hM.matrix_linear_eq_lem_6810 _ (hG i j)
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, Ξ (complexAnalyticDef_36 γ v) = Ξ v ∧ N (complexAnalyticDef_36 γ v) = N v ∧ ∀ p, Y p (complexAnalyticDef_36 γ v) = Y p v := by
    intro γ hγ v core_arithmetic_eq_lem_15176
    obtain ⟨ε, hε, hl⟩ := hF.zmod_eq_lem_226 γ hγ
    have h1 : ∀ A B : AbelianHeightsNs14 g ℂ, (ε • (complexAnalyticDef_30 ℂ γ * A))ᵀ * Matrix.J (Fin g) ℂ * (ε • (complexAnalyticDef_30 ℂ γ * B)) =
        Aᵀ * Matrix.J (Fin g) ℂ * B := fun A B => by
      conv_rhs => rw [← core_arithmetic_eq_lem_11582 ℂ γ]
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hε, one_smul, transpose_mul,
        Matrix.mul_assoc]
    refine ⟨?_, by simp only [N, hl v core_arithmetic_eq_lem_15176, h1], fun p => ?_⟩
    · ext p k
      have hk : IsAnalyticMatrixMatrixEqPred ℂ (fun y => of fun (_ _ : Unit) => U.x y (f k)) U.Ω := fun _ _ => hM.matrix_linear_eq_lem_6810 _ (hM.co k).2
      have := deriv_eq_of_matrix_lem_6 complex_analytic_mem_lem_50 hk hk hγ 1 (fun y hy => by rw [Matrix.one_mul, (U.schemes_curves_eq_lem_248 γ hγ y hy).2]) core_arithmetic_eq_lem_15176 (X p v)
      rw [Matrix.one_mul, hF.deriv_mem_fld_4 γ hγ v core_arithmetic_eq_lem_15176] at this
      exact congrFun (congrFun this ()) ()
    · simp only [Y]
      rw [← hF.deriv_mem_fld_4 γ hγ v core_arithmetic_eq_lem_15176, deriv_eq_of_matrix_lem_6 complex_analytic_mem_lem_50 han han hγ (ε • complexAnalyticDef_30 ℂ γ)
        (fun y hy => by rw [hl y hy, Matrix.smul_mul]) core_arithmetic_eq_lem_15176, hl v core_arithmetic_eq_lem_15176, Matrix.smul_mul (a := ε) (complexAnalyticDef_30 ℂ γ), h1]
  have hL : ∀ v ∈ U.Ω, ∀ t : complexAnalyticDef_106 g → ℂ, fderiv ℂ x v (∑ p, t p • X p v) = t ᵥ* Ξ v := fun v core_arithmetic_eq_lem_15176 t => by
    funext k
    rw [hx v core_arithmetic_eq_lem_15176]
    simp only [map_sum, map_smul, smul_eq_mul, vecMul, dotProduct, Ξ, of_apply]
  let W : Set (complexAnalyticDef_90 g) := {v | v ∈ U.Ω ∧ (Ξ v).det ≠ 0 ∧ (G v).det ≠ 0}
  have h_eq_hyp_8942 : IsOpen W := isOpen_iff_mem_nhds.2 fun v core_arithmetic_eq_lem_15176 =>
    Filter.Eventually.and (U.isOpen.mem_nhds core_arithmetic_eq_lem_15176.1)
      (((hM.matrix_linear_eq_lem_6810 _ h_step_hyp_60028.det v core_arithmetic_eq_lem_15176.1).continuousAt.eventually_ne core_arithmetic_eq_lem_15176.2.1).and
        ((hM.matrix_linear_eq_lem_6810 _ hG.det v core_arithmetic_eq_lem_15176.1).continuousAt.eventually_ne core_arithmetic_eq_lem_15176.2.2))
  have hsur : ∀ v ∈ W, ∀ y, fderiv ℂ x v (∑ p, (y ᵥ* (Ξ v)⁻¹) p • X p v) = y := fun v core_arithmetic_eq_lem_15176 y => by
    rw [hL v core_arithmetic_eq_lem_15176.1, vecMul_vecMul, nonsing_inv_mul _ core_arithmetic_eq_lem_15176.2.1.isUnit, vecMul_one]
  have hinj : ∀ v ∈ W, Function.Injective (fderiv ℂ x v) := fun v core_arithmetic_eq_lem_15176 =>
    (LinearMap.injective_iff_surjective (f := (fderiv ℂ x v).toLinearMap)).2 fun y => ⟨_, hsur v core_arithmetic_eq_lem_15176 y⟩
  have h_tot_deg_le_hyp_6 : ∀ v ∈ W, (N v).det ≠ 0 := fun v core_arithmetic_eq_lem_15176 => by
    simp only [N, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero core_arithmetic_eq_lem_15176.2.2 (isUnit_det_J (Fin g) ℂ).ne_zero) core_arithmetic_eq_lem_15176.2.2
  obtain ⟨-, mvpoly_poly_log_height_exists_lem_14, h_eq_hyp_6194, hiv, -⟩ := n0 _ _ W x
  let 𝓐 : Subalgebra ℂ (complexAnalyticDef_90 g → ℂ) :=
    { carrier := {φ | AnalyticOnNhd ℂ φ W ∧ ComplexAnalyticNs22 W x φ}
      mul_mem' := fun h h' => ⟨h.1.mul h'.1, (h_eq_hyp_6194 _ _ h.2 h'.2).2⟩
      add_mem' := fun h h' => ⟨h.1.add h'.1, (h_eq_hyp_6194 _ _ h.2 h'.2).1⟩
      algebraMap_mem' := fun c => ⟨analyticOnNhd_const, by
        show ComplexAnalyticNs22 W x fun _ => c
        simpa using mvpoly_poly_log_height_exists_lem_14 (MvPolynomial.C c)⟩ }
  have hA : ∀ {n : Type} {F : complexAnalyticDef_90 g → Matrix n n ℂ}, MatrixLinearNs382 𝓜 F →
      (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, F (complexAnalyticDef_36 γ v) = F v) → MatrixLinearNs382 𝓐 F := fun h h' i j =>
    ⟨(hM.matrix_linear_eq_lem_6810 _ (h i j)).mono fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1,
      (hM.alg _ (h i j) fun γ hγ v core_arithmetic_eq_lem_15176 => by simp only [h' γ hγ v core_arithmetic_eq_lem_15176]).mono fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1⟩
  have hI : ∀ φ ∈ 𝓐, (∀ v ∈ W, φ v ≠ 0) → (fun v => (φ v)⁻¹) ∈ 𝓐 := fun φ h h0 =>
    ⟨fun v core_arithmetic_eq_lem_15176 => (h.1 v core_arithmetic_eq_lem_15176).inv (h0 v core_arithmetic_eq_lem_15176), hiv φ h.2 h0⟩
  have h_eq_hyp_8390 := hA h_step_hyp_60028 fun γ hγ v core_arithmetic_eq_lem_15176 => (hinv γ hγ v core_arithmetic_eq_lem_15176).1
  have coreArithmeticDef_1432 := hA hN fun γ hγ v core_arithmetic_eq_lem_15176 => (hinv γ hγ v core_arithmetic_eq_lem_15176).2.1
  have hB : ∀ k, MatrixLinearNs382 𝓐 fun v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v) := fun k i j => by
    simp only [Matrix.sum_apply]
    exact sum_mem_lem_2140 _ fun p => ((coreArithmeticDef_1432.core_arithmetic_eq_lem_90 (hI _ coreArithmeticDef_1432.det h_tot_deg_le_hyp_6)).mul
      (hA (hY p) fun γ hγ v core_arithmetic_eq_lem_15176 => (hinv γ hγ v core_arithmetic_eq_lem_15176).2.2 p)).smul
        (h_eq_hyp_8390.core_arithmetic_eq_lem_90 (hI _ h_eq_hyp_8390.det fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2.1) k p) i j
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v core_arithmetic_eq_lem_15176 => ?_, hF.flag, h_eq_hyp_8942,
    ⟨hv1, fun h0 => ?_, hF.det⟩, fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1, hinj, analyticOnNhd_const,
    fun v core_arithmetic_eq_lem_15176 => ⟨one_ne_zero, core_arithmetic_eq_lem_15176.2.2⟩, fun k i j => (hB k i j).1, fun v core_arithmetic_eq_lem_15176 w => ?_,
    fun j => (hM.abs_eq_lem_1334 j).mono fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1, fun k i j => (hB k i j).2⟩, rfl, rfl, rfl⟩
  · obtain ⟨ε, hε, hl⟩ := hF.zmod_eq_lem_226 γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v core_arithmetic_eq_lem_15176⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 hF.ind t (hch h1)))
  · simp only [Pi.one_apply, inv_one, one_smul]
    have h1 : G v * ((N v)⁻¹ * ((G v)ᵀ * Matrix.J (Fin g) ℂ)) = 1 :=
      mul_eq_one_comm.1 (by rw [Matrix.mul_assoc]; exact nonsing_inv_mul _ (h_tot_deg_le_hyp_6 v core_arithmetic_eq_lem_15176).isUnit)
    have h2 : ∀ p, G v * ((N v)⁻¹ * Y p v) = convexMeasureDef_96 ℂ G v (X p v) := fun p => by
      simp only [Y]
      rw [← Matrix.mul_assoc (N v)⁻¹, ← Matrix.mul_assoc (G v), h1, Matrix.one_mul]
    conv_lhs => rw [← hinj v core_arithmetic_eq_lem_15176 (hsur v core_arithmetic_eq_lem_15176 (fderiv ℂ x v w)), sum_eq_of_matrix_lem_96]
    simp only [Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, h2, smul_smul, ← hx v core_arithmetic_eq_lem_15176.1]
    rw [Finset.sum_comm]
    simp only [vecMul, dotProduct, Finset.sum_smul]

end MatrixLinearNs2372.MatrixLinearNs1428
