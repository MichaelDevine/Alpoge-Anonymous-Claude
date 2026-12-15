import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428CoeffMvpolyPoly
import Proofs.ComplexAnalytic.MatrixLinearNs1428Field
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart4
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure ComplexAnalyticStruct4 {g : ℕ} {m : Type} [Fintype m] (U : MatrixLinearNs1134 g m) (𝓜 : Subalgebra ℂ (complexAnalyticDef_90 g → ℂ))
    (X : complexAnalyticDef_106 g → complexAnalyticDef_90 g → complexAnalyticDef_90 g) (G : complexAnalyticDef_90 g → AbelianHeightsNs14 g ℂ) : Prop where
  matrix_linear_mem_lem_2454 : ∀ p q, (fun v => X p v q) ∈ 𝓜
  prop_fld_1290 : ∀ i j, (fun v => G v i j) ∈ 𝓜
  deriv_mem_fld_4 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (complexAnalyticDef_36 γ) v (X p v) = X p (complexAnalyticDef_36 γ v)
  zmod_eq_lem_226 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (complexAnalyticDef_36 γ v) = ε • (complexAnalyticDef_30 ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂

theorem det_exists_lem (complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred162) (h_step_hyp_62000 : IsDetDerivNeZeroPred) {g : ℕ} {m : Type} [Fintype m] {U : MatrixLinearNs1134 g m} {f : complexAnalyticDef_106 g → m}
    {𝓜 : Subalgebra ℂ (complexAnalyticDef_90 g → ℂ)} (hM : ComplexAnalyticNs168 U f 𝓜) (W : complexAnalyticDef_90 g → ArtinGaloisNs1088 g) (ι : complexAnalyticDef_90 g → ℂ) (n : ℕ) (hn : 0 < n)
    (hW : ∀ i j, (fun v => W v i j) ∈ 𝓜) (hι : ι ∈ 𝓜) (h_step_hyp_28838 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (complexAnalyticDef_36 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (complexAnalyticDef_36 γ v) * (den γ.1 (sym v)).det ^ n = ι v) :
    ∃ X G, ComplexAnalyticStruct4 U 𝓜 X G ∧ ∀ v1 ∈ U.Ω, (W v1).det ≠ 0 → ι v1 ≠ 0 →
      LinearIndependent ℂ (fun p => X p v1) ∧ (G v1).det ≠ 0 := by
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
  refine ⟨X, fun v => fromCols (of fun i a => convexMeasureDef_96 ℂ ArtinGaloisNs444 v (X ⟨(a, a), le_rfl⟩ v) i a) (ArtinGaloisNs444 v), ⟨hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl⟩, fun v1 hv1 hd h_le_hyp_10096 => ?_⟩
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
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero h_le_hyp_10096 (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (h_step_hyp_848 v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  constructor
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
    beta_reduce
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem complex_analytic_eq_lem_186 : IsComplexAnalyticEqPred298 := by
  intro complex_analytic_mem_lem_50 h_step_hyp_62000 n0 g m _ U f 𝓜 hM W₀ ι n hn h_step_hyp_49882 hι h_step_hyp_28838
  obtain ⟨X, G, hF, matrix_linear_exists_lem_288⟩ := det_exists_lem complex_analytic_mem_lem_50 h_step_hyp_62000 hM W₀ ι n hn h_step_hyp_49882 hι h_step_hyp_28838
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
  have h_iff_hyp_68 : ∀ v, v ∈ W ↔ v ∈ U.Ω ∧ (Ξ v).det * (N v).det ≠ 0 := fun v =>
    ⟨fun core_arithmetic_eq_lem_15176 => ⟨core_arithmetic_eq_lem_15176.1, mul_ne_zero core_arithmetic_eq_lem_15176.2.1 (h_tot_deg_le_hyp_6 v core_arithmetic_eq_lem_15176)⟩, fun core_arithmetic_eq_lem_15176 => ⟨core_arithmetic_eq_lem_15176.1, left_ne_zero_of_mul core_arithmetic_eq_lem_15176.2, fun h0 =>
      core_arithmetic_eq_lem_15176.2 (by simp only [N, det_mul, h0, mul_zero])⟩⟩
  refine ⟨fun v => (Ξ v).det * (N v).det, 𝓜.mul_mem h_step_hyp_60028.det hN.det,
    fun γ hγ v core_arithmetic_eq_lem_15176 => by simp only [(hinv γ hγ v core_arithmetic_eq_lem_15176).1, (hinv γ hγ v core_arithmetic_eq_lem_15176).2.1],
    fun v1 hv1 hd h_le_hyp_10096 hch => ((h_iff_hyp_68 v1).1 ⟨hv1, fun h0 => ?_, (matrix_linear_exists_lem_288 v1 hv1 hd h_le_hyp_10096).2⟩).2, fun v1 hv1 hδ => ?_⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 (matrix_linear_exists_lem_288 v1 hv1 hd h_le_hyp_10096).1 t (hch h1)))
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v core_arithmetic_eq_lem_15176 => ?_, hF.flag, h_eq_hyp_8942,
    (h_iff_hyp_68 v1).2 ⟨hv1, hδ⟩, fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1, hinj, analyticOnNhd_const,
    fun v core_arithmetic_eq_lem_15176 => ⟨one_ne_zero, core_arithmetic_eq_lem_15176.2.2⟩, fun k i j => (hB k i j).1, fun v core_arithmetic_eq_lem_15176 w => ?_,
    fun j => (hM.abs_eq_lem_1334 j).mono fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1, fun k i j => (hB k i j).2⟩, rfl, rfl, Set.ext h_iff_hyp_68, hG,
    fun γ hγ => ⟨fun v core_arithmetic_eq_lem_15176 k => by
      simp only [(hinv γ hγ v core_arithmetic_eq_lem_15176.1).1, (hinv γ hγ v core_arithmetic_eq_lem_15176.1).2.1, (hinv γ hγ v core_arithmetic_eq_lem_15176.1).2.2], hF.zmod_eq_lem_226 γ hγ⟩⟩
  · obtain ⟨ε, hε, hl⟩ := hF.zmod_eq_lem_226 γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v core_arithmetic_eq_lem_15176⟩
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


theorem complex_analytic_eq_lem_598 : IsComplexAnalyticEqPred242 := by
  intro val_fld_4862 val_fld_6506 c1 val_fld_4870 val_fld_3594 f1 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 g m _ U P hP IsConvexMeasureExistsPred82
  set Z := MvPolynomial.zeroLocus ℂ P with h_step_hyp_32496
  have h_mem_hyp_1406 : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have coeff_ne_zero_of_val_lem : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at h_mem_hyp_1406
    exact hP.ne_top h_mem_hyp_1406.symm
  obtain ⟨s, hind, halg⟩ := (val_fld_4862 _ m Z id).1 coeff_ne_zero_of_val_lem
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have h_inj_hyp_40 : ComplexAnalyticNs160 Z fun z => z ∘ i := hind.complex_analytic_eq_of_inj_lem e.injective
  have h_step_hyp_4280 : ∀ j, ComplexAnalyticNs22 Z (fun z => z ∘ i) fun z => z j := fun j =>
    ComplexAnalyticNs22.complex_analytic_prop_of_inj_lem e.symm.injective (by simpa [i] using halg j)
  choose R hR h_step_hyp_14068 using h_step_hyp_4280
  obtain ⟨Q, hQ⟩ := val_fld_6506 (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, zmodDef_250 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => zmodDef_250 A (z ∘ i) (z j)) hc
    have h2 := h_step_hyp_14068 j z hz
    simp only [zmodDef_250, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ h_inj_hyp_40 heq
  rw [h_mem_hyp_1406] at hdom
  have polynomial_rings_eq_lem_148 : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [h_step_hyp_32496, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨polynomial_rings_lt_lem_158, σ, hσ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := linear_recurrence_eq_lem_228 g m _ U Q Z i polynomial_rings_eq_lem_148 IsConvexMeasureExistsPred82 heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and matrix_linear_eq_of_mvpoly_poly_lem_12.eventually_nhds)
  have h_coeff_eq_hyp_48 : ∀ w ∈ ball polynomial_rings_lt_lem_158 r, (w, σ w) ∈ IsMvpolyPolyAbsEventuallyPred U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := polynomial_rings_lt_lem_158) hr
  obtain ⟨Γ, hΓ, hcov⟩ := val_fld_4870 g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158) (h_coeff_eq_hyp_48 _ h0)
  have hgr : ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, σ w) ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U Q) (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball polynomial_rings_lt_lem_158 r) := (convex_ball polynomial_rings_lt_lem_158 r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_coeff_eq_hyp_48 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have h_step_hyp_61992 : ∀ p ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U Q) (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_coeff_eq_hyp_48 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U Q) (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158), ∀ j,
      AnalyticAt ℂ (fun q : WittSubspaceNs134 g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : WittSubspaceNs134 g (Fin s.card) Empty => q.2.1) (U.matrix_linear_eq_lem_6810 _ (h_step_hyp_61992 p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U Q) (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨h_step_hyp_61992 p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact val_fld_3594 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨polynomial_rings_lt_lem_158, σ, hσ.continuousAt, (hgr.and matrix_linear_eq_of_mvpoly_poly_lem_12).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact val_fld_3594 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨polynomial_rings_lt_lem_158, σ, hσ.continuousAt, (hgr.and matrix_linear_eq_of_mvpoly_poly_lem_12).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    linear_recurrence_eq_lem_836 g m U _ P i Q.h _ Γ hP h_inj_hyp_40 (fun j => ⟨R j, hR j, h_step_hyp_14068 j⟩) hΓ hcov hconn.nonempty hS⟩


end OptimalSubvarieties.MatrixLinearNs1428
