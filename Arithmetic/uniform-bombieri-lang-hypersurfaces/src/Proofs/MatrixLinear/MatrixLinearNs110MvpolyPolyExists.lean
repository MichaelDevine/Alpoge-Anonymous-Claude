import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Metric Set Topology Filter

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 matrixNormSumDef convexMeasureDef_898)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private lemma mvpoly_poly_exists_lem_42 {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) {S : Set (Space2 n)}
    {w : Space2 n} (hS : S ∈ 𝓝 w) : ∃ ζ ∈ S, MvPolynomial.eval ζ Q ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine hQ (MvPolynomial.funext_set (fun i => ball (w i) ε)
    (fun i => infinite_of_mem_nhds (w i) (ball_mem_nhds (w i) hε)) fun x hx => ?_)
  rw [map_zero]
  apply hcon x
  apply hball
  rw [ball_pi w hε]
  exact hx

private lemma exp_norm_le_of_mvpoly_poly_lem (H : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : Space2 n, ‖MvPolynomial.eval ζ H‖ ≤ C * (1 + matrixNormSumDef ζ) ^ H.totalDegree := by
  refine ⟨∑ s ∈ H.support, ‖H.coeff s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ζ => ?_⟩
  have h_step_hyp_41780 : 0 ≤ matrixNormSumDef ζ := Finset.sum_nonneg fun _ _ => by positivity
  have hT : 1 ≤ 1 + matrixNormSumDef ζ := by linarith
  have h_step_hyp_46074 : ∀ i, ‖ζ i‖ ≤ 1 + matrixNormSumDef ζ := fun i => by
    have hi : ‖ζ i‖ ^ 2 ≤ matrixNormSumDef ζ :=
      Finset.single_le_sum (f := fun j => ‖ζ j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ζ i‖ - 1)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ζ i ^ s i‖ ≤ ∏ i, (1 + matrixNormSumDef ζ) ^ s i := by
        simp_rw [norm_pow]
        gcongr with i
        exact h_step_hyp_46074 i
    _ = (1 + matrixNormSumDef ζ) ^ ∑ i, s i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + matrixNormSumDef ζ) ^ H.totalDegree := by
        refine pow_le_pow_right₀ hT ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma tensor_liouville_eq_zero_lem_2 {R : Subalgebra k K} (φ : PolynomialRingsNs1702 R) : φ.val 1 = 1 := by
  simp only [PolynomialRingsNs1702.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma artin_galois_mem_lem_24 {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (φ : PolynomialRingsNs1702 R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  simp only [PolynomialRingsNs1702.val, ha, hb, R.mul_mem ha hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private lemma matrix_det_eq_lem_232 {R : Subalgebra k K} {z : Fin n → K} {D : Fin n → Derivation k K K}
    (h : ∀ i j, D j (z i) ∈ R) :
    matrix_linear_eq_lem_128 D z ∈ R ∧ ∀ φ : PolynomialRingsNs1702 R, φ.val (matrix_linear_eq_lem_128 D z) = (Matrix.of fun i j => φ.val (D j (z i))).det := by
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨D j (z i), h i j⟩
  have e : ((M.det : R) : K) = matrix_linear_eq_lem_128 D z := by
    change (R.val : R →+* K) M.det = _
    rw [RingHom.map_det]
    rfl
  refine ⟨e ▸ M.det.2, fun φ => ?_⟩
  have hmem : matrix_linear_eq_lem_128 D z ∈ R := e ▸ M.det.2
  simp only [PolynomialRingsNs1702.val, hmem, ↓reduceDIte]
  have e' : (⟨matrix_linear_eq_lem_128 D z, hmem⟩ : R) = M.det := Subtype.ext e.symm
  rw [e', show (show R →ₐ[k] ℂ from φ) M.det = ((show R →ₐ[k] ℂ from φ) : R →+* ℂ) M.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [M, h i j]
  rfl

private lemma matrix_linear_eq_lem_4818 (R : Subalgebra k K) : T2Space (PolynomialRingsNs1702 R) := by
  refine T2Space.of_injective_continuous (f := fun (φ : PolynomialRingsNs1702 R) (s : K) => φ.val s) (fun φ ψ hφψ => ?_)
    continuous_induced_dom
  refine AlgHom.ext (φ₁ := (show R →ₐ[k] ℂ from φ)) (φ₂ := (show R →ₐ[k] ℂ from ψ)) fun s => ?_
  have := congrFun hφψ s
  simpa [PolynomialRingsNs1702.val, s.2] using this

private lemma cont_prop_lem_82 {R : Subalgebra k K} {ι : Type} (s : ι → K) :
    Continuous (PolynomialRingsNs1702.suppCoeffDef s : PolynomialRingsNs1702 R → ι → ℂ) :=
  continuous_pi fun i => (continuous_apply (s i)).comp
    (continuous_induced_dom (f := fun (φ : PolynomialRingsNs1702 R) (t : K) => φ.val t))

private lemma det_deriv_eq_lem_8 {R : Subalgebra k K} {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n} {z : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : IsDerivMemPred U D) (hz : ∀ i, z i ∈ R) (h_step_hyp_59684 : ∀ i, U.ComplexAnalyticNs154 (PolynomialRingsNs1702.val (z i)))
    {O : Set (Space2 n)} {σ : Space2 n → PolynomialRingsNs1702 R} (hσ : U.IsDiffOnDiffMemPred O σ) {ζ : Space2 n} (hζ : ζ ∈ O) :
    (fderiv ℂ (PolynomialRingsNs1702.suppCoeffDef z ∘ σ) ζ).det = (σ ζ).val (matrix_linear_eq_lem_128 D z) := by
  have hdiff : ∀ i, DifferentiableAt ℂ (PolynomialRingsNs1702.val (z i) ∘ σ) ζ := fun i =>
    ((h_step_hyp_59684 i) O σ hσ ζ hζ).differentiableAt (hσ.1.mem_nhds hζ)
  have hF : (PolynomialRingsNs1702.suppCoeffDef z ∘ σ) = fun w i => (PolynomialRingsNs1702.val (z i) ∘ σ) w := rfl
  rw [hF, fderiv_pi hdiff, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    (matrix_det_eq_lem_232 fun i j => (hD (z i) (hz i) j).1).2]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Matrix.of_apply]
  exact (hD (z i) (hz i) j).2 O σ hσ ζ hζ

private lemma mvpoly_poly_eq_lem_316 (matrix_linear_prop_of_norm_lem_16 : IsMvpolyPolyProdExistsPred2) {X : Type} [TopologicalSpace X] {U : MatrixLinearNs626 X n}
    (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : Fin n → X → ℂ} (hf : ∀ i, U.MatrixLinearNs1264 (f i)) (H : MvPolynomial (Fin n) ℂ) :
    U.MatrixLinearNs1264 fun x => MvPolynomial.eval (fun i => f i x) H := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, h_eq_hyp_6194, -⟩ := matrix_linear_prop_of_norm_lem_16 n X U hU
  induction H using MvPolynomial.induction_on with
  | C a => simpa using matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.C a)
  | add p q hp hq =>
    convert (h_eq_hyp_6194 _ _ hp hq).1 using 1
    funext x
    simp
  | mul_X p i hp =>
    convert (h_eq_hyp_6194 _ _ hp (hf i)).2 using 1
    funext x
    simp

private lemma matrix_linear_eq_lem_2962 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {R : Subalgebra k K} {U : MatrixLinearNs626 (PolynomialRingsNs1702 R) n}
    {ξ z : Fin n → K} {D : Fin n → Derivation k K K} (hU : PolynomialRingsStruct86 U ξ D) (hz : ∀ i, z i ∈ R)
    (coeff_ne_zero_of_val_lem : ∀ φ : PolynomialRingsNs1702 R, φ.val (matrix_linear_eq_lem_128 D z) ≠ 0) : U.Indep (fun i => PolynomialRingsNs1702.val (z i)) 1 := by
  intro Q hQ
  obtain ⟨h_eq_hyp_6454, hconn⟩ := hU.core_arithmetic_prop_lem_162
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have h_step_hyp_52592 := h_eq_hyp_6454.2.1 x₀ hx₀
  have hopen : IsOpen {ζ : Space2 n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ h_step_hyp_52592
  obtain ⟨-, -, h_step_hyp_21932, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n (PolynomialRingsNs1702 R) U h_eq_hyp_6454
  obtain ⟨σ, hσ, hbij⟩ := h_step_hyp_21932 (ball (U.p x₀) r) isOpen_ball (convex_ball _ _) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij _ (mem_ball_self hr)).surjOn (show x₀ ∈ U.abs_le_lem_6 (U.p x₀) from ⟨hx₀, rfl⟩)
  have h_step_hyp_59684 : ∀ j, U.ComplexAnalyticNs154 (PolynomialRingsNs1702.val (z j)) := fun j => (hU.matrix_linear_prop_of_norm_lem_16 _ (hz j)).1
  have h_eq_hyp_2488 : AnalyticAt ℂ (PolynomialRingsNs1702.suppCoeffDef z ∘ σ i) (U.p x₀) := by
    have : ∀ j, AnalyticAt ℂ (PolynomialRingsNs1702.val (z j) ∘ σ i) (U.p x₀) := fun j =>
      ((witt_subspace_eq_of_mvpoly_poly_lem_350.core_arithmetic_eq_lem_13762.coreArithmeticDef_1122 n _ isOpen_ball).1 _ (h_step_hyp_59684 j _ _ (hσ i))).1 _ (mem_ball_self hr)
    exact AnalyticAt.pi this
  have h_matrix_det_eq_zero_hyp : (fderiv ℂ (PolynomialRingsNs1702.suppCoeffDef z ∘ σ i) (U.p x₀)).det ≠ 0 := by
    rw [det_deriv_eq_lem_8 hU.val_fld_1528 hz h_step_hyp_59684 (hσ i) (mem_ball_self hr)]
    exact coeff_ne_zero_of_val_lem _
  let e := (LinearMap.equivOfDetNeZero _ h_matrix_det_eq_zero_hyp).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (PolynomialRingsNs1702.suppCoeffDef z ∘ σ i) (e : Space2 n →L[ℂ] Space2 n) (U.p x₀) :=
    h_eq_hyp_2488.hasStrictFDerivAt
  have hmem : (PolynomialRingsNs1702.suppCoeffDef z ∘ σ i) '' ball (U.p x₀) r ∈ 𝓝 ((PolynomialRingsNs1702.suppCoeffDef z ∘ σ i) (U.p x₀)) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨w, ⟨ζ, hζ, rfl⟩, hw⟩ := mvpoly_poly_exists_lem_42 hQ hmem
  refine ⟨σ i ζ, ((hσ i).2.2 ζ hζ).1, one_ne_zero, ?_⟩
  simp only [Pi.one_apply, div_one]
  exact hw

private lemma matrix_linear_prop_of_mvpoly_poly_lem_174 {X : Type} [TopologicalSpace X] {V : MatrixLinearNs626 X n} (hV : V.IsMvpolyPolyAbsNeZeroPred2) {q : X → Space2 n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0)
    (h_le_hyp_4384 : ∀ x ∈ V.Ω, MvPolynomial.eval (q x) H ≠ 0) : (⟨V.Ω, q, V.Δ * H⟩ : MatrixLinearNs626 X n).IsMvpolyPolyAbsNeZeroPred2 := by
  obtain ⟨hΔ, h_step_hyp_61992, hcov, hfin⟩ := hV
  refine ⟨mul_ne_zero hΔ hH, fun x hx => ?_, fun ξ hξ => ?_, fun ξ => (hfin ξ).subset ?_⟩
  · show MvPolynomial.eval (q x) (V.Δ * H) ≠ 0
    rw [MvPolynomial.eval_mul, ← hq x hx]
    exact mul_ne_zero (h_step_hyp_61992 x hx) (by rw [hq x hx]; exact h_le_hyp_4384 x hx)
  · have hres : (V.Ω.domRestrict q : V.Ω → Space2 n) = V.Ω.domRestrict V.p :=
      funext fun x => (hq x.1 x.2).symm
    have h_step_hyp_30254 : MvPolynomial.eval ξ (V.Δ * H) ≠ 0 := hξ
    rw [MvPolynomial.eval_mul] at h_step_hyp_30254
    show IsEvenlyCovered (V.Ω.domRestrict q) ξ _
    rw [hres]
    exact hcov ξ (left_ne_zero_of_mul h_step_hyp_30254)
  · rintro x ⟨hx, h_step_hyp_49748⟩
    exact ⟨hx, by rw [mem_preimage, hq x hx]; exact h_step_hyp_49748⟩

private lemma polynomial_rings_eq_lem_1782 {X : Type} [TopologicalSpace X] {V : MatrixLinearNs626 X n} (hΔ : V.Δ ≠ 0) {q : X → Space2 n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0) {f : X → ℂ} (hf : V.MatrixLinearNs1264 f) :
    (⟨V.Ω, q, V.Δ * H⟩ : MatrixLinearNs626 X n).MatrixLinearNs1264 f := by
  obtain ⟨h_step_hyp_59684, a, C, hC⟩ := hf
  obtain ⟨C', h_le_hyp_15100, hC'⟩ := exp_norm_le_of_mvpoly_poly_lem H
  refine ⟨fun O σ hσ => h_step_hyp_59684 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1, ?_⟩⟩, a, C' ^ a * max C 0,
    fun x hx => ?_⟩
  · rw [hq _ (hσ.2.2 ξ hξ).1]
    exact (hσ.2.2 ξ hξ).2
  · show ‖MvPolynomial.eval (q x) (V.Δ * H)‖ ^ a * ‖f x‖ ≤
      C' ^ a * max C 0 * (1 + matrixNormSumDef (q x)) ^ (a * ((V.Δ * H).totalDegree + 1))
    have h1 := hC x hx
    rw [hq x hx] at h1
    have hT : 1 ≤ 1 + matrixNormSumDef (q x) := by
      have : 0 ≤ matrixNormSumDef (q x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    rw [MvPolynomial.eval_mul, norm_mul, mul_pow, MvPolynomial.totalDegree_mul_of_isDomain hΔ hH]
    have h2 : ‖MvPolynomial.eval (q x) H‖ ^ a ≤ (C' * (1 + matrixNormSumDef (q x)) ^ H.totalDegree) ^ a :=
      pow_le_pow_left₀ (norm_nonneg _) (hC' _) _
    have h3 : ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖ ≤
        max C 0 * (1 + matrixNormSumDef (q x)) ^ (a * (V.Δ.totalDegree + 1)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖MvPolynomial.eval (q x) H‖ ^ a * ‖f x‖
        = ‖MvPolynomial.eval (q x) H‖ ^ a * (‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖) := by ring
      _ ≤ (C' * (1 + matrixNormSumDef (q x)) ^ H.totalDegree) ^ a *
          (max C 0 * (1 + matrixNormSumDef (q x)) ^ (a * (V.Δ.totalDegree + 1))) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = C' ^ a * max C 0 * (1 + matrixNormSumDef (q x)) ^ (a * (V.Δ.totalDegree + H.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul]
        rw [show a * (V.Δ.totalDegree + H.totalDegree + 1) = H.totalDegree * a + a * (V.Δ.totalDegree + 1) by ring,
          pow_add]
        ring

private lemma polynomial_rings_prop_of_prod_lem_2 (IsMvpolyPolyAbsEventuallyPred : IsMvpolyPolyDerivNeZeroPred) {X : Type} [TopologicalSpace X] [T2Space X] {V : MatrixLinearNs626 X n}
    (hV : V.IsMvpolyPolyAbsNeZeroPred2) {q : X → Space2 n} (hqc : Continuous q) (hq : ∀ x ∈ V.Ω, V.p x = q x) {x : X}
    (hx : x ∈ closure V.Ω) (hΔ : MvPolynomial.eval (q x) V.Δ ≠ 0) : x ∈ V.Ω := by
  obtain ⟨-, -, h_coeff_eq_hyp_48, -⟩ := IsMvpolyPolyAbsEventuallyPred n X V hV
  have hopen : IsOpen {ζ : Space2 n | MvPolynomial.eval ζ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (q x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := h_coeff_eq_hyp_48 (ball (q x) ε) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  have hr : ε / 2 < ε := half_lt_self hε
  have hsub : closedBall (q x) (ε / 2) ⊆ ball (q x) ε := closedBall_subset_ball hr
  set C : Set X := ⋃ i, σ i '' closedBall (q x) (ε / 2)
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_closedBall (q x) (ε / 2)).image_of_continuousOn ((hσ i).2.1.mono hsub)
  have h_step_hyp_40454 : C ⊆ V.Ω := by
    rintro _ ⟨_, ⟨i, rfl⟩, ζ, hζ, rfl⟩
    exact ((hσ i).2.2 ζ (hsub hζ)).1
  have h_step_hyp_38928 : V.Ω ∩ q ⁻¹' ball (q x) (ε / 2) ⊆ C := by
    rintro y ⟨hy, polynomial_rings_eq_lem_3176⟩
    have h_mem_hyp_2612 : q y ∈ ball (q x) ε := ball_subset_ball hr.le polynomial_rings_eq_lem_3176
    have h_step_hyp_26934 : y ∈ V.abs_le_lem_6 (q y) := ⟨hy, by simp [hq y hy]⟩
    obtain ⟨i, -, hi⟩ := (hbij (q y) h_mem_hyp_2612).surjOn h_step_hyp_26934
    exact mem_iUnion.2 ⟨i, q y, ball_subset_closedBall polynomial_rings_eq_lem_3176, hi⟩
  have hxq : x ∈ q ⁻¹' ball (q x) (ε / 2) := mem_ball_self (half_pos hε)
  have polynomial_rings_eq_lem_148 : x ∈ closure (q ⁻¹' ball (q x) (ε / 2) ∩ V.Ω) :=
    (isOpen_ball.preimage hqc).inter_closure ⟨hxq, hx⟩
  rw [inter_comm] at polynomial_rings_eq_lem_148
  exact h_step_hyp_40454 (hC.isClosed.closure_subset_iff.2 h_step_hyp_38928 polynomial_rings_eq_lem_148)

theorem matrix_linear_mem_lem_2498 : IsWittSubspaceEqPred66 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 _ k K _ _ _ _ n R U ξ z D hU hz h_step_hyp_5298 hinv
  have h_step_hyp_11802 : ∀ i j, D j (z i) ∈ R := fun i j => (hU.val_fld_1528 (z i) (hz i) j).1
  obtain ⟨h_lt_hyp_1456, -⟩ := matrix_det_eq_lem_232 h_step_hyp_11802
  have coeff_ne_zero_of_val_lem : ∀ φ : PolynomialRingsNs1702 R, φ.val (matrix_linear_eq_lem_128 D z) ≠ 0 := by
    intro φ h
    have := artin_galois_mem_lem_24 h_lt_hyp_1456 hinv φ
    rw [mul_inv_cancel₀ h_step_hyp_5298, tensor_liouville_eq_zero_lem_2, h, zero_mul] at this
    exact one_ne_zero this
  have hind : U.Indep (fun i => PolynomialRingsNs1702.val (z i)) 1 := matrix_linear_eq_lem_2962 witt_subspace_eq_of_mvpoly_poly_lem_350 hU hz coeff_ne_zero_of_val_lem
  refine ⟨hind, fun H hH => ?_⟩
  have h_step_hyp_40768 : ∀ i, U.MatrixLinearNs1264 (PolynomialRingsNs1702.val (z i)) := fun i => hU.matrix_linear_prop_of_norm_lem_16 _ (hz i)
  have h_step_hyp_39228 : U.MatrixLinearNs1264 fun φ : PolynomialRingsNs1702 R => MvPolynomial.eval (φ.suppCoeffDef z) H :=
    mvpoly_poly_eq_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350.matrix_linear_prop_of_norm_lem_16 hU.core_arithmetic_prop_lem_162.1 h_step_hyp_40768 H
  have hgne : ∃ x ∈ U.Ω, MvPolynomial.eval (x.suppCoeffDef z) H ≠ 0 := by
    obtain ⟨x, hx, -, hQ⟩ := hind H hH
    simp only [Pi.one_apply, div_one] at hQ
    exact ⟨x, hx, hQ⟩
  have matrix_linear_le_lem_796 : U.MatrixLinearNs1264 (1 : PolynomialRingsNs1702 R → ℂ) := by
    have := hU.matrix_linear_prop_of_norm_lem_16 1 R.one_mem
    convert this using 1
    funext φ
    exact (tensor_liouville_eq_zero_lem_2 φ).symm
  obtain ⟨-, core_arithmetic_eq_of_has_deriv_lem_2⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.val_fld_3178 n (PolynomialRingsNs1702 R) U (fun φ => MvPolynomial.eval (φ.suppCoeffDef z) H) hU.core_arithmetic_prop_lem_162 h_step_hyp_39228 hgne
  obtain ⟨V, J, h_mem_hyp_1362, hV⟩ := core_arithmetic_eq_of_has_deriv_lem_2 (fun i => PolynomialRingsNs1702.val (z i)) 1 h_step_hyp_40768 matrix_linear_le_lem_796 hind
  have h_step_hyp_34172 : ∀ x ∈ V.Ω, V.p x = x.suppCoeffDef z := fun x hx => funext fun i => by
    simpa [PolynomialRingsNs1702.suppCoeffDef] using (hV x hx).2.2 i
  obtain ⟨hVs, h_nonempty_hyp_18, ⟨h, h_step_hyp_9368, h_subset_hyp_188, h_step_hyp_46074⟩, h_eq_hyp_1534, -, -, -⟩ := h_mem_hyp_1362
  have val_fld_5230 : ∀ x ∈ V.Ω, MvPolynomial.eval (x.suppCoeffDef z) H ≠ 0 := fun x hx => (hV x hx).1
  have := matrix_linear_eq_lem_4818 R
  refine ⟨⟨V.Ω, PolynomialRingsNs1702.suppCoeffDef z, V.Δ * H⟩, PolynomialRingsNs1702.val (matrix_linear_eq_lem_128 D z), ⟨matrix_linear_prop_of_mvpoly_poly_lem_174 hVs h_step_hyp_34172 hH val_fld_5230, h_nonempty_hyp_18,
    ⟨h, h_step_hyp_9368, h_subset_hyp_188, fun i => ?_⟩, fun f hf => polynomial_rings_eq_lem_1782 hVs.1 h_step_hyp_34172 hH (h_eq_hyp_1534 f hf),
    polynomial_rings_eq_lem_1782 hVs.1 h_step_hyp_34172 hH (h_eq_hyp_1534 _ (hU.matrix_linear_prop_of_norm_lem_16 _ h_lt_hyp_1456)), fun x _ => coeff_ne_zero_of_val_lem x,
    fun O σ hσ ζ hζ _ => det_deriv_eq_lem_8 hU.val_fld_1528 hz (fun i => (h_step_hyp_40768 i).1) hσ hζ⟩, ?_, ?_,
    fun φ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨f, hf, hfe⟩ := h_step_hyp_46074 i
    refine ⟨f, hf, fun x hx => ?_⟩
    show x.suppCoeffDef z i * h x = f x
    rw [← h_step_hyp_34172 x hx]
    exact hfe x hx
  · ext x
    constructor
    · intro hx
      have hxU : x ∈ U.Ω := by rw [h_subset_hyp_188] at hx; exact hx.1
      refine ⟨hxU, ?_⟩
      rw [MvPolynomial.eval_mul]
      exact mul_ne_zero (by rw [← h_step_hyp_34172 x hx]; exact hVs.2.1 x hx) (val_fld_5230 x hx)
    · rintro ⟨hxU, hx⟩
      rw [MvPolynomial.eval_mul] at hx
      have h_cont_eq_hyp : x ∈ closure V.Ω := by
        obtain ⟨y, hy⟩ := h_nonempty_hyp_18
        have hy' := hy
        rw [h_subset_hyp_188] at hy'
        have := (witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n (PolynomialRingsNs1702 R) U hU.core_arithmetic_prop_lem_162.1).2.2.2.2.2.2.1 hU.core_arithmetic_prop_lem_162.2.isPreconnected h h_step_hyp_9368.1
          ⟨y, hy'.1, hy'.2⟩ |>.1 hxU
        rwa [h_subset_hyp_188]
      exact polynomial_rings_prop_of_prod_lem_2 witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem hVs (cont_prop_lem_82 z) h_step_hyp_34172 h_cont_eq_hyp (left_ne_zero_of_mul hx)
  · intro ζ hζ
    rw [MvPolynomial.eval_mul] at hζ
    exact right_ne_zero_of_mul hζ

end Arithmetic2.MilnorWood.MatrixLinearNs110
