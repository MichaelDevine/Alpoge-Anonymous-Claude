import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct
import Proofs.CoreArithmetic.WittSubspaceNs1056AbelianHeights260

set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs144
open Matrix Complex Filter Topology MatrixLinearNs642.B PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 OptimalSubvarieties.MatrixLinearNs1428

section
variable {𝕜 E A : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedField A]
  [NormedAlgebra 𝕜 A] {x : E}
  {κ : Type} [Fintype κ] [DecidableEq κ] {F G : E → Matrix κ κ A}
variable (𝕜) in
def ComplexAnalyticNs176 (F : E → Matrix κ κ A) (x : E) : Prop := ∀ i j, AnalyticAt 𝕜 (fun w => F w i j) x
section
omit [DecidableEq κ]
lemma ComplexAnalyticNs176.mul (a : ComplexAnalyticNs176 𝕜 F x) (b : ComplexAnalyticNs176 𝕜 G x) : ComplexAnalyticNs176 𝕜 (fun w => F w * G w) x := fun i j =>
  Finset.analyticAt_fun_sum _ fun k _ => (a i k).mul (b k j)
lemma ComplexAnalyticNs176.matrix_linear_eq_lem_120 (a : ComplexAnalyticNs176 𝕜 F x) {v : E → κ → A} (b : AnalyticAt 𝕜 v x) : AnalyticAt 𝕜 (fun w => F w *ᵥ v w) x :=
  AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun k _ =>
    (a i k).mul ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k)
omit [Fintype κ]
lemma ComplexAnalyticNs176.const (M : Matrix κ κ A) : ComplexAnalyticNs176 𝕜 (fun _ : E => M) x := fun _ _ => analyticAt_const
lemma ComplexAnalyticNs176.add (a : ComplexAnalyticNs176 𝕜 F x) (b : ComplexAnalyticNs176 𝕜 G x) : ComplexAnalyticNs176 𝕜 (fun w => F w + G w) x := fun i j => (a i j).add (b i j)
lemma ComplexAnalyticNs176.core_arithmetic_prop_lem_12 (a : ComplexAnalyticNs176 𝕜 F x) (b : ComplexAnalyticNs176 𝕜 G x) : ComplexAnalyticNs176 𝕜 (fun w => F w - G w) x := fun i j => (a i j).sub (b i j)
lemma ComplexAnalyticNs176.mvpoly_poly_eq_lem_14 (a : ComplexAnalyticNs176 𝕜 F x) : ComplexAnalyticNs176 𝕜 (fun w => -F w) x := fun i j => (a i j).neg
lemma ComplexAnalyticNs176.smul (a : ComplexAnalyticNs176 𝕜 F x) (s : A) : ComplexAnalyticNs176 𝕜 (fun w => s • F w) x := fun i j => analyticAt_const.mul (a i j)
end
lemma ComplexAnalyticNs176.cont_measurable_norm_eq_lem (a : ComplexAnalyticNs176 𝕜 F x) : ComplexAnalyticNs176 𝕜 (fun w => F w ^ 2) x := by simp only [pow_two]; exact a.mul a
lemma ComplexAnalyticNs176.det (a : ComplexAnalyticNs176 𝕜 F x) : AnalyticAt 𝕜 (fun w => (F w).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
lemma ComplexAnalyticNs176.core_arithmetic_eq_lem_90 (a : ComplexAnalyticNs176 𝕜 F x) (d : (F x).det ≠ 0) : ComplexAnalyticNs176 𝕜 (fun w => (F w)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_apply]
  refine (a.det.inv d).mul (ComplexAnalyticNs176.det (F := fun w => (F w).updateRow j (Pi.single i 1)) fun p q => ?_)
  rcases eq_or_ne p j with rfl | e
  · simp only [updateRow_self]; exact analyticAt_const
  · simp only [updateRow_ne e]; exact a p q
lemma ComplexAnalyticNs176.ad {n : ℕ} (L : MatrixMatrixSumStruct n) {v : E → Fin n → A} (b : AnalyticAt 𝕜 v x) : ComplexAnalyticNs176 𝕜 (fun w => ad L A (v w)) x := fun i j => by
  simp only [PureShimura.ad, Matrix.sum_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k).mul analyticAt_const
end

lemma matrix_linear_prop_of_mvpoly_poly_lem_16 {𝕜 E F : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →ₗ[𝕜] F) (x : E) : AnalyticAt 𝕜 f x :=
  (LinearMap.toContinuousLinearMap f).analyticAt x

lemma diff_prop_of_deriv_lem_2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : E → F} {v : E}
    (d : DifferentiableAt ℝ φ v) (h : ∀ w, fderiv ℝ φ v (I • w) = I • fderiv ℝ φ v w) : DifferentiableAt ℂ φ v := by
  have k : ∀ (s : ℂ) w, fderiv ℝ φ v (s • w) = s • fderiv ℝ φ v w := fun s w => by
    rw [← re_add_im s]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, h]
  exact (differentiableAt_iff_restrictScalars ℝ d).2 ⟨{ fderiv ℝ φ v with map_smul' := k }, rfl⟩

lemma complex_analytic_eventually_lem_46 {n : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) : 0 ∈ Lie.core_arithmetic_mem_lem_4 L J :=
  ⟨zero_mem _, by rw [matrix_linear_eq_lem_13338, map_zero, zero_pow two_ne_zero, sub_zero, mul_one]; exact matrix_eq_zero_lem_168.2⟩

lemma complex_analytic_eventually_lem_18 {n : ℕ} {L : MatrixMatrixSumStruct n} {J b₀ : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (h : b₀ ∈ Lie.core_arithmetic_mem_lem_4 L J) :
    ∀ᶠ b in 𝓝 b₀, b ∈ Lie.pp L J → b ∈ Lie.core_arithmetic_mem_lem_4 L J := by
  have cS : Continuous fun b => Lie.matrixMatrixDef_250 L J * (1 - ad L ℝ b ^ 2) := continuous_matrix fun i j =>
    continuous_iff_continuousAt.2 fun v =>
      ((ComplexAnalyticNs176.const _).mul ((ComplexAnalyticNs176.const 1).core_arithmetic_prop_lem_12 (ComplexAnalyticNs176.ad (𝕜 := ℝ) L analyticAt_id).cont_measurable_norm_eq_lem) i j).continuousAt
  refine (MatrixLinearNs642.MatrixLinearNs2296.cone_2 (X := IsPolynomialRingsEqPred490 n ℝ) (V := IsPolynomialRingsEqPred490 n ℝ) (E := {q | q.2 ⬝ᵥ (Lie.matrixMatrixDef_250 L J * (1 - ad L ℝ q.1 ^ 2)) *ᵥ q.2 ≤ 0})
    (isClosed_le (continuous_snd.dotProduct ((cS.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const)
    (fun x v s h => ?_) (x₀ := b₀) fun u k => by_contra fun u0 => (h.2.dotProduct_mulVec_pos u0).not_ge k).mono
      fun x hx m => ⟨m, .of_dotProduct_mulVec_pos ?_ fun u u0 => not_le.1 fun k => u0 (hx u k)⟩
  · change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ 0
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h
  · change (Lie.matrixMatrixDef_250 L J * (1 - ad L ℝ x ^ 2))ᵀ = _
    rw [transpose_mul, show (Lie.matrixMatrixDef_250 L J)ᵀ = Lie.matrixMatrixDef_250 L J from matrix_eq_zero_lem_168.2.1, transpose_sub, transpose_one, pow_two,
      transpose_mul, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, sym matrix_eq_zero_lem_168 m, ← mul_assoc, sym matrix_eq_zero_lem_168 m, mul_assoc]

variable {D : PolynomialRingsNs280} (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244)
include hc ce

theorem tensor_liouville_eq_lem_346 {y₁ y : IsPolynomialRingsEqPred490 D.n ℝ} (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : AnalyticAt ℝ (D.co y₁) y := by
  have a : ComplexAnalyticNs176 ℝ D.artinGaloisDef_152 y := .ad D.L (matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixLinearDef_406 D.n) y)
  have p : ComplexAnalyticNs176 ℝ D.pm y := ((a.smul I).core_arithmetic_prop_lem_12 a.cont_measurable_norm_eq_lem).smul _
  exact ((((p.mul (.const _)).add (((ComplexAnalyticNs176.const 1).core_arithmetic_prop_lem_12 p).mul (.const _))).core_arithmetic_eq_lem_90 (lin_indep_det_exists_of_matrix_lem hc ce h₁ h)).matrix_linear_eq_lem_120
    (p.matrix_linear_eq_lem_120 analyticAt_const)).const_smul (c := I)

theorem abelian_heights_lt_lem_46 {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) {z : IsPolynomialRingsEqPred490 D.n ℂ}
    (hz : z = mvpoly_poly_eq_lem_10 D.y₀ + I • B *ᵥ v) (w : Fin N → ℂ) :
    ad D.L ℂ z *ᵥ mvpoly_poly_eq_lem_10 (fderiv ℝ pt v w) + I • ad D.L ℂ (B *ᵥ w) *ᵥ mvpoly_poly_eq_lem_10 (pt v) =
      I • (mvpoly_poly_eq_lem_10 (fderiv ℝ pt v w) - I • B *ᵥ w) := by
  have mv : ∀ (M : CoreArithmeticNs1920 D.n ℂ) {y : ℝ → IsPolynomialRingsEqPred490 D.n ℂ} {y'}, HasDerivAt y y' 0 → HasDerivAt (fun t => M *ᵥ y t) (M *ᵥ y') 0 :=
    fun M _ _ h => ((LinearMap.toContinuousLinearMap M.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have y : HasDerivAt (fun t : ℝ => mvpoly_poly_eq_lem_10 (pt (v + t • w))) (mvpoly_poly_eq_lem_10 (fderiv ℝ pt v w)) 0 :=
    (LinearMap.toContinuousLinearMap (matrixLinearDef_406 D.n)).hasFDerivAt.comp_hasDerivAt 0
      (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
  have a := (mv (ad D.L ℂ z) y).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_smul ((mv (ad D.L ℂ (B *ᵥ w)) y).fun_const_smul I))
  have b := (y.fun_sub (((hasDerivAt_id' (0 : ℝ)).smul_const (I • B *ᵥ w)).const_add z)).fun_const_smul I
  have := a.unique (b.congr_of_eventuallyEq ?_)
  · simpa only [zero_smul, zero_add, add_zero, one_smul] using this
  filter_upwards [(show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by simpa using l.continuousAt.tendsto).eventually h]
    with t ⟨h1, h2⟩
  have r := (rel hc ce matrix_linear_mem_lem_1022 h1).2
  have s : D.artinGaloisDef_152 (pt (v + t • w)) *ᵥ mvpoly_poly_eq_lem_10 (pt (v + t • w)) = 0 := by
    have := matrix_eq_lem_1910 (L := D.L) (mvpoly_poly_eq_lem_10 (pt (v + t • w))) (mvpoly_poly_eq_lem_10 (pt (v + t • w)))
    change ad D.L ℂ _ *ᵥ _ = 0
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  rw [h2, mulVec_add, mulVec_smul, smul_add, ← add_assoc, ← hz, smul_comm I t] at r
  rw [← r, mulVec_sub, s, zero_sub, mulVec_add, mulVec_smul, mulVec_smul, matrix_eq_lem_1910 z, matrix_eq_lem_1910 (B *ᵥ w), neg_add, smul_neg,
    smul_neg]
  rfl

theorem sumDef {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) (w : Fin N → ℂ) :
    fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := by
  obtain ⟨z, hz⟩ : ∃ z, z = mvpoly_poly_eq_lem_10 D.y₀ + I • B *ᵥ v := ⟨_, rfl⟩
  have k := abelian_heights_lt_lem_46 hc ce B d h hz
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  have r := (rel hc ce matrix_linear_mem_lem_1022 h1).2
  rw [h2, ← hz] at r
  have a := k w
  have b := k (I • w)
  rw [mulVec_smul, matrix_linear_eq_lem_13338 (I • _), map_smul (matrixDef_478 D.L ℂ), smul_mulVec, ← matrix_linear_eq_lem_13338] at b
  have e := (core_arithmetic_mem_lem_522 (L := D.L) (J := -pt v) (ξ := mvpoly_poly_eq_lem_10 (fderiv ℝ pt v w) + I • mvpoly_poly_eq_lem_10 (fderiv ℝ pt v (I • w))) (by
    rw [core_arithmetic_eq_lem_23362 (-_), map_neg, matrix_linear_eq_lem_13338, map_neg, neg_mulVec, neg_smul, neg_inj]
    refine linear_recurrence_eq_lem_486 (E := (D.artinGaloisDef_152 (pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (convexMeasureDef_696 (core_arithmetic_mem_lem_1270 h1)) (shift r) ?_
    rw [mulVecLin_apply, mulVecLin_apply, matrix_linear_eq_lem_13338 (_ - z), map_sub, sub_mulVec, ← matrix_linear_eq_lem_13338 z, mulVec_add (ad D.L ℂ z),
      mulVec_smul (ad D.L ℂ z)]
    refine congrArg (HSub.hSub (D.artinGaloisDef_152 (pt v) *ᵥ _)) ?_
    linear_combination (norm := module) -a - I • b +
      I_mul_I • (I • ad D.L ℂ (B *ᵥ w) *ᵥ mvpoly_poly_eq_lem_10 (pt v) + (I * I) • B *ᵥ w))).2
  have := congrArg (coreArithmeticDef_2772 D.n) e
  rw [core_arithmetic_eq_lem_11126, Lie.IsMvpolyPolyMvpolyLePred2, matrix_eq_lem_576, matrix_eq_lem_576, Lie.matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_13338, map_neg, neg_mulVec] at this
  exact this.symm

theorem ex (diff_det_deriv_eq_lem : DiffOnDiffAnalyticStruct) (D : PolynomialRingsNs280) : Nonempty (ComplexAnalyticNs30 D) := by
  obtain ⟨bij, IsNormLePred22, IsMvpolyPolyCardExistsPred10, -⟩ := hc _ D.L D.y₀ D.mem
  let V := LinearMap.range (D.pm D.y₀).mulVecLin
  let b := Module.finBasis ℂ V
  let T := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective T := Subtype.val_injective.comp b.equivFun.symm.injective
  obtain ⟨F, hF⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have ArtinGaloisNs2422 : ∀ v, F (T v) = v := LinearMap.congr_fun hF
  have MatrixLinearTypeclass : ∀ v, D.artinGaloisDef_152 D.y₀ *ᵥ T v = -I • T v := fun v => by
    obtain ⟨x, e⟩ := (b.equivFun.symm v).2
    rw [show T v = D.pm D.y₀ *ᵥ x from e.symm]
    exact core_arithmetic_eq_lem_19226 D.mem x
  have IsSuppCoeffTotDegExistsPred : ∀ ξ, D.artinGaloisDef_152 D.y₀ *ᵥ ξ = -I • ξ → T (F ξ) = ξ := fun ξ e => by
    have : T (b.equivFun ⟨ξ, ξ, core_arithmetic_eq_lem_17600 e⟩) = ξ := by simp [T]
    rw [← this, ArtinGaloisNs2422]
  have h_mem_hyp_196 := LinearMap.toMatrix'_mulVec T
  let R := coreArithmeticDef_1744 D.n ∘ₗ T.restrictScalars ℝ
  let pt := fun v => Lie.MatrixLinearNs1182 D.L D.y₀ (R v)
  let cd := fun y => F (D.co D.y₀ y)
  have p1 : ∀ v ∈ R ⁻¹' Lie.core_arithmetic_mem_lem_4 D.L D.y₀, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = T v := fun v h =>
    ⟨bij.mapsTo h, ((ce D _ matrix_linear_mem_lem_1022).2.2 _ h).1.trans (core_arithmetic_mem_lem_522 (MatrixLinearTypeclass v)).2⟩
  have p2 : ∀ y ∈ D.X, cd y ∈ R ⁻¹' Lie.core_arithmetic_mem_lem_4 D.L D.y₀ ∧ pt (cd y) = y := fun y h => by
    obtain ⟨a, ha, e1, e2⟩ := matrix_linear_eq_of_matrix_lem_4 hc ce matrix_linear_mem_lem_1022 h
    have : R (cd y) = a := by
      change coreArithmeticDef_1744 _ (T (F _)) = a
      rw [IsSuppCoeffTotDegExistsPred _ (rel hc ce matrix_linear_mem_lem_1022 h).1, e2, Lie.IsMvpolyPolyMvpolyLePred2, core_arithmetic_eq_lem_11126]
    exact ⟨show R (cd y) ∈ _ from this ▸ ha, (congrArg _ this).trans e1.symm⟩
  have core_arithmetic_ne_zero_lem_70 : ∀ v ∈ R ⁻¹' Lie.core_arithmetic_mem_lem_4 D.L D.y₀, cd (pt v) = v := fun v h => (congrArg F (p1 v h).2).trans (ArtinGaloisNs2422 v)
  have matrixLinearDef_978 : ∀ v, ComplexAnalyticNs176 ℝ (fun v => ad D.L ℝ (R v)) v := fun v => .ad D.L (matrix_linear_prop_of_mvpoly_poly_lem_16 R v)
  have op : IsOpen (R ⁻¹' Lie.core_arithmetic_mem_lem_4 D.L D.y₀) := isOpen_iff_mem_nhds.2 fun v h =>
    ((matrix_linear_prop_of_mvpoly_poly_lem_16 R v).continuousAt.eventually (complex_analytic_eventually_lem_18 D.mem h)).mono fun x hx => hx (core_arithmetic_mem_lem_522 (MatrixLinearTypeclass x)).1
  have a1 : AnalyticOnNhd ℝ pt (R ⁻¹' Lie.core_arithmetic_mem_lem_4 D.L D.y₀) := fun v h =>
    ((((ComplexAnalyticNs176.const 1).core_arithmetic_prop_lem_12 (matrixLinearDef_978 v)).core_arithmetic_eq_lem_90 (tensor_liouville_prop_lem_2 h)).mul ((ComplexAnalyticNs176.const 1).add (matrixLinearDef_978 v))).matrix_linear_eq_lem_120 analyticAt_const
  have a2 : ∀ y ∈ D.X, AnalyticAt ℝ cd y := fun y h => (matrix_linear_prop_of_mvpoly_poly_lem_16 (F.restrictScalars ℝ) _).comp (tensor_liouville_eq_lem_346 hc ce matrix_linear_mem_lem_1022 h)
  have c : ∀ v ∈ R ⁻¹' Lie.core_arithmetic_mem_lem_4 D.L D.y₀, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := fun v h =>
    sumDef hc ce (LinearMap.toMatrix' T) (a1 v h).differentiableAt
      (mem_of_superset (op.mem_nhds h) fun x hx => ⟨(p1 x hx).1, (p1 x hx).2.trans (h_mem_hyp_196 x).symm⟩)
  refine ⟨⟨_, LinearMap.toMatrix' T, R ⁻¹' Lie.core_arithmetic_mem_lem_4 D.L D.y₀, pt, cd, ⟨op, IsNormLePred22.linear_preimage R, ?_,
    fun v w e => inj (by rwa [h_mem_hyp_196, h_mem_hyp_196] at e), ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, h_mem_hyp_196, core_arithmetic_eq_lem_17600 (MatrixLinearTypeclass v)]⟩,
    ⟨fun v h => ⟨(p1 v h).1, core_arithmetic_ne_zero_lem_70 v h⟩, fun y h => ⟨(p2 y h).1, (p2 y h).2, (h_mem_hyp_196 _).trans (IsSuppCoeffTotDegExistsPred _ (rel hc ce matrix_linear_mem_lem_1022 h).1)⟩⟩,
    ⟨a1, fun y h => (a2 y h).continuousAt.continuousWithinAt⟩, c, fun γ hγ => ?_⟩⟩
  · obtain ⟨K, -, hK⟩ := R.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 fun v w e => inj (by
      rw [← (core_arithmetic_mem_lem_522 (MatrixLinearTypeclass v)).2, ← (core_arithmetic_mem_lem_522 (MatrixLinearTypeclass w)).2]
      exact congrArg _ e))
    exact hK.isBounded_preimage IsMvpolyPolyCardExistsPred10
  let g := LinearMap.toContinuousLinearMap (artinGaloisDef_1108 ℝ γ).mulVecLin
  have d : DifferentiableOn ℂ (fun v => cd (arithmeticAction γ (pt v))) (R ⁻¹' Lie.core_arithmetic_mem_lem_4 D.L D.y₀) := fun v h => by
    have m := polynomial_rings_mem_lem_578 hγ (p1 v h).1
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := p2 _ m
    have d1 := g.hasFDerivAt.comp v (a1 v h).differentiableAt.hasFDerivAt
    have d2 : DifferentiableAt ℝ (fun v => cd (arithmeticAction γ (pt v))) v :=
      DifferentiableAt.comp (g := cd) (f := g ∘ pt) v (a2 _ m).differentiableAt d1.differentiableAt
    have d3 := (a1 _ m1).differentiableAt.hasFDerivAt
    have e1 := (HasFDerivAt.comp (g := pt) (f := fun v => cd (arithmeticAction γ (pt v))) v d3 d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq
      (mem_of_superset (op.mem_nhds h) fun x hx => (p2 _ (polynomial_rings_mem_lem_578 hγ (p1 x hx).1)).2))
    have e2 := (HasFDerivAt.comp (g := cd) (f := pt) _ (a2 _ (p1 _ m1).1).differentiableAt.hasFDerivAt d3).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (op.mem_nhds m1) core_arithmetic_ne_zero_lem_70))
    have matrix_linear_eq_lem_9940 : ∀ w, fderiv ℝ pt (cd (arithmeticAction γ (pt v))) (fderiv ℝ (fun v => cd (arithmeticAction γ (pt v))) v w) =
        artinGaloisDef_1108 ℝ γ *ᵥ fderiv ℝ pt v w := fun w => congrArg (· w) e1
    refine (diff_prop_of_deriv_lem_2 d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ pt (cd (arithmeticAction γ (pt v))))
      (g := fderiv ℝ cd (pt (cd (arithmeticAction γ (pt v))))) (fun w => congrArg (· w) e2) ?_).differentiableWithinAt
    rw [matrix_linear_eq_lem_9940, c v h, c _ m1, matrix_linear_eq_lem_9940, log_sum_prod_exists_lem, mulVec_neg, mulVec_mulVec, mulVec_mulVec, matrix_linear_eq_lem_11240 hγ]
    rfl
  exact fun v h => AnalyticAt.pi fun p => diff_det_deriv_eq_lem _ _ _ op (differentiableOn_pi.1 d p) v h

theorem norm_exists_lem_134 (diff_det_deriv_eq_lem : DiffOnDiffAnalyticStruct) : IsDiffExistsPred10 := fun D => by
  obtain ⟨c⟩ := ex hc ce diff_det_deriv_eq_lem D
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : IsPolynomialRingsEqPred490 D.n P := c.B.map MvPolynomial.C *ᵥ MvPolynomial.X
  let e : IsPolynomialRingsEqPred490 D.n P → CoreArithmeticNs1920 D.n P := fun Z => 1 + ad D.L P Z + (MvPolynomial.C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 fun i => MvPolynomial.eval v (Z i) := fun v Z => by
    have a : (MvPolynomial.eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => MvPolynomial.eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, PolynomialRingsNs280.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (MvPolynomial.eval v) _ (Q p q)).trans
      (congrArg (· * MvPolynomial.eval v (Q p q)) (MvPolynomial.eval_C _)))
  have IsConvexMeasureExistsPred82 : ∀ v i, MvPolynomial.eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v =>
    (he v Z).trans (congrArg _ (funext (IsConvexMeasureExistsPred82 v)))
  have e2 : ∀ v, (MvPolynomial.eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (funext fun i => (map_neg _ _).trans (congrArg _ (IsConvexMeasureExistsPred82 v i))))
  refine ⟨c, fun M => ⟨fun γ v => c.cd (arithmeticAction γ.1 (c.pt v)), (Units.coeHom _).comp (D.core_arithmetic_eq_of_matrix_lem_476 M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, matrix_linear_eq_zero_lem_112 D.mem⟩⟩
  · exact (congrArg c.cd (congrFun MatrixLinearNs642.WittSubspaceNs304.core_arithmetic_eq_lem_248 _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.artin_galois_prop_lem_1672 _ (combinatorics_graph_le_lem_676 γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (MatrixLinearNs642.WittSubspaceNs304.core_arithmetic_eq_lem_24950 _ _) _)
  · have : (MvPolynomial.eval v).mapMatrix (e (-Z) * e Z) = (MvPolynomial.eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact core_arithmetic_eq_zero_lem_140 D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact core_arithmetic_eq_lem_19226 D.mem _)
    exact congrFun (congrFun this p) q

end PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs144
