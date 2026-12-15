import Proofs.CoreArithmetic.CoreArithmeticNs1408MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.CoreArithmeticNs1408
open Matrix Complex Filter Topology NormedSpace
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 IsArtinGaloisExistsPred448 PolynomialRingsMapsNs)
open PureShimura.N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476 matrix_linear_eq_lem_2506 matrix_linear_eq_lem_110)
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 artin_galois_eq_lem_7100 E core_arithmetic_eq_lem_25450)
open PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs144 (ComplexAnalyticNs176)
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {ξ η Z Z' : IsPolynomialRingsEqPred490 D.n ℂ} {G : CoreArithmeticNs1920 D.n ℂ}

def primeDef_224 (A B : CoreArithmeticNs1920 D.n ℂ) : N.CoreArithmeticNs2252 D.n →L[ℂ] N.CoreArithmeticNs2252 D.n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => of.symm (A * of M * B)
      map_add' := fun M N => (congrArg (· * B) (mul_add A (of M) (of N))).trans (add_mul _ _ _)
      map_smul' := fun c M => (congrArg (· * B) (Matrix.mul_smul A c (of M))).trans (Matrix.smul_mul _ _ _) }
theorem matrix_has_deriv_eq_lem (A B M : CoreArithmeticNs1920 D.n ℂ) : primeDef_224 A B M = (A * M * B : CoreArithmeticNs1920 D.n ℂ) := rfl
section
open scoped Matrix.Norms.Operator
theorem has_deriv_eq_lem_4 (A : CoreArithmeticNs1920 D.n ℂ) : HasDerivAt (F := N.CoreArithmeticNs2252 D.n) (fun t : ℂ => (exp (t • A) : CoreArithmeticNs1920 D.n ℂ)) A 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have := (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const A (0 : ℂ))
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this
end
open scoped Matrix.Norms.Elementwise
theorem polynomial_rings_mem_of_has_deriv_deriv_lem (Z : IsPolynomialRingsEqPred490 D.n ℂ) : ∃ γ : ℂ → CoreArithmeticNs1920 D.n ℂ, γ 0 = 1 ∧ (∀ t, MatrixLinearNs34 D (γ t)) ∧
    HasDerivAt (F := N.CoreArithmeticNs2252 D.n) γ (ad D.L ℂ Z) 0 :=
  ⟨fun t => exp (t • ad D.L ℂ Z), by simp only [zero_smul, NormedSpace.exp_zero], fun t => by
    simp only [← L.matrix_linear_eq_zero_lem_1314]
    exact ⟨isUnit_det_of_right_inverse (L.core_arithmetic_eq_lem_19690 _), L.core_arithmetic_mem_lem_320 _⟩, has_deriv_eq_lem_4 _⟩
theorem mvpoly_poly_supp_eq_zero_lem_18 : D.co x x = 0 := by
  rw [PolynomialRingsNs280.co, show D.pm x *ᵥ mvpoly_poly_eq_lem_10 x = 0 from N.CoreArithmeticNs322.core_arithmetic_eq_zero_lem_154 (N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_986 _), mulVec_zero, smul_zero]
theorem core_arithmetic_eq_lem_1408 : D.e2 0 = 1 := by rw [PolynomialRingsNs280.e2, L.sum_eq_zero_lem_176]; simp
theorem core_arithmetic_eq_lem_23220 (G : CoreArithmeticNs1920 D.n ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : D.detDef_26 G x = D.detDef_26 (G * E D x) D.y₀ := by
  rw [PolynomialRingsNs280.detDef_26, PolynomialRingsNs280.detDef_26, mvpoly_poly_supp_eq_zero_lem_18, core_arithmetic_eq_lem_1408, mul_one, mul_assoc _ G]
theorem core_arithmetic_eq_lem_16368 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {A : F → CoreArithmeticNs1920 D.n ℂ} {p : F} (h : PolynomialRingsRingNs (coreArithmeticDef_1116 p) A)
    (x : IsPolynomialRingsEqPred490 D.n ℝ) : AnalyticAt ℂ (fun q => D.detDef_26 (A q) x) p :=
  ComplexAnalyticNs176.det (𝕜 := ℂ) (((((PolynomialRingsRingNs.const _).mul h).mul (PolynomialRingsRingNs.const _)).mul (PolynomialRingsRingNs.const _)).add (PolynomialRingsRingNs.const _))

variable (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448)
include ch artinGaloisDef_260
theorem has_deriv_eq_lem_94 {γ : ℂ → CoreArithmeticNs1920 D.n ℂ} (h0 : γ 0 = 1) (h : HasDerivAt (F := N.CoreArithmeticNs2252 D.n) γ (ad D.L ℂ Z) 0) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.detDef_26 (γ t) x) (la D Z (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := det_has_deriv_eq_lem (n := D.n)
  have := a.comp_hasDerivAt_of_eq 0 (((primeDef_224 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (E D x * D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).hasFDerivAt.comp_hasDerivAt 0 h).add_const
    (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀ : CoreArithmeticNs1920 D.n ℂ)) (Eq.trans (by rw [h0, mul_one, ← mul_assoc, (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx).2.2, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62, add_sub_cancel])
      (congrArg (fun M : CoreArithmeticNs1920 D.n ℂ => M + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)) (matrix_has_deriv_eq_lem _ _ (γ 0)).symm))
  exact (this.congr_deriv ((congrArg A (matrix_has_deriv_eq_lem _ _ _)).trans (b _))).congr_of_eventuallyEq
    (Eventually.of_forall fun t => congrArg (fun M : CoreArithmeticNs1920 D.n ℂ => det (M + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)))
      ((mul_assoc _ _ _).trans (matrix_has_deriv_eq_lem _ _ _).symm))
theorem polynomial_rings_mem_of_separable_val_lem (hx : x ∈ D.X) (a : MatrixLinearNs34 D G) : IsTensorLiouvilleMemPred2 D G x y ↔ IsTensorLiouvilleMemPred2 D (G * E D x) D.y₀ y :=
  (((artinGaloisDef_260 D).2.2 _ mvpoly_poly_coeff_le_lem_62).2.2.2 _ _ (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx).1 (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx).2.1).2.1 _ _ a

variable (IsNormAbsLtPred : N.IsAbsExistsPred366)
include IsNormAbsLtPred
theorem zmodZmodDef_10 (a : MatrixLinearNs34 D G) (t : IsTensorLiouvilleMemPred2 D G D.y₀ y) : ∃ Ψ : N.CoreArithmeticNs2252 D.n → IsPolynomialRingsEqPred490 D.n ℂ, AnalyticAt ℂ Ψ G ∧
    (∀ Z, fderiv ℂ Ψ G (ad D.L ℂ Z * G : CoreArithmeticNs1920 D.n ℂ) = V D Z (D.co D.y₀ y)) ∧
    ∀ O ∈ 𝓝[D.X] y, ∀ᶠ M in 𝓝 G, MatrixLinearNs34 D M → ∃ y' ∈ O, IsTensorLiouvilleMemPred2 D M D.y₀ y' ∧ D.co D.y₀ y' = Ψ M := by
  obtain ⟨Φ, core_arithmetic_mem_of_det_lem, b, h⟩ := IsNormAbsLtPred D _ mvpoly_poly_coeff_le_lem_62 _ mvpoly_poly_coeff_le_lem_62
  obtain ⟨_, -, -, h'⟩ := IsNormAbsLtPred D _ mvpoly_poly_coeff_le_lem_62 _ t.1
  have hy := t.1
  have i := artin_galois_iff_lem_460 ch hy
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy
  have matrix_linear_eq_lem_12938 := matrix_linear_eq_lem_110 c1 i'
  have u := mul_nonsing_inv _ a.1
  have e : primeDef_224 (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) G = (1 : CoreArithmeticNs1920 D.n ℂ) := by
    rw [matrix_has_deriv_eq_lem, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, i]
  have m := fun x hx G y a t => (((artinGaloisDef_260 D).2.2 x hx).2.2.2 G y a t).2.1
  refine ⟨fun M => D.co D.y₀ y + Φ (primeDef_224 (D.e2 (-D.co D.y₀ y)) (G⁻¹ * E D y) M),
    analyticAt_const.add (core_arithmetic_mem_of_det_lem.comp_of_eq (ContinuousLinearMap.analyticAt _ _) e), fun Z => ?_, fun O hO => ?_⟩
  · have hf := (congrArg (HasFDerivAt Φ (fderiv ℂ Φ (1 : CoreArithmeticNs1920 D.n ℂ))) e).mpr core_arithmetic_mem_of_det_lem.differentiableAt.hasFDerivAt
    refine (DFunLike.congr_fun ((hf.comp _ (primeDef_224 _ _).hasFDerivAt).const_add _).fderiv _).trans
      ((congrArg (fderiv ℂ Φ (1 : CoreArithmeticNs1920 D.n ℂ)) (?_ : D.e2 _ * (_ * G) * (G⁻¹ * E D y) = ad D.L ℂ _)).trans (b _ rfl))
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, matrix_linear_eq_lem_12938.2, mul_assoc, i, mul_one]
  have t1 : Tendsto (fun M : CoreArithmeticNs1920 D.n ℂ => D.e2 (-D.co D.y₀ y) * M * (G⁻¹ * E D y)) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' ((continuous_const.mul continuous_id).mul continuous_const) _ _ ((matrix_has_deriv_eq_lem _ _ _).symm.trans e)
  have t2 : Tendsto (fun M : CoreArithmeticNs1920 D.n ℂ => M * G⁻¹) (𝓝 G) (𝓝 1) :=
    Continuous.tendsto' (continuous_id.mul continuous_const) _ _ u
  filter_upwards [t1.eventually (h _ univ_mem), t2.eventually (h' O hO)] with M witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 AlgClosureLoc2
  have a1 := matrix_linear_eq_lem_2506 (matrix_linear_eq_lem_2506 matrix_linear_eq_lem_12938 AlgClosureLoc2) (matrix_linear_eq_lem_2506 (matrix_linear_eq_lem_110 a u) c1)
  have a2 := matrix_linear_eq_lem_2506 AlgClosureLoc2 (matrix_linear_eq_lem_110 a u)
  obtain ⟨z, -, core_arithmetic_le_lem_1694, y2⟩ := witt_subspace_eq_lem_336 a1
  obtain ⟨y', o, t', -⟩ := core_arithmetic_exists_lem_182 a2
  refine ⟨y', o, nonsing_inv_mul_cancel_right _ M a.1 ▸ (m _ mvpoly_poly_coeff_le_lem_62 _ _ a t _ _ a2).1 t',
    (core_arithmetic_eq_lem_2910 ch ((polynomial_rings_mem_of_separable_val_lem ch artinGaloisDef_260 core_arithmetic_le_lem_1694.1 c1).1 ((m _ mvpoly_poly_coeff_le_lem_62 _ _ a1 core_arithmetic_le_lem_1694 _ _ c1).2 ?_)) ?_ ?_).trans
      (congrArg (_ + ·) (y2.trans (congrArg Φ (matrix_has_deriv_eq_lem _ _ _).symm)))⟩
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, i', one_mul]
    exact (polynomial_rings_mem_of_separable_val_lem ch artinGaloisDef_260 hy a2).1 t'
  · rw [← mulVec_mulVec, core_arithmetic_eq_lem_22708 (core_arithmetic_eq_of_prime_lem_4 ch core_arithmetic_le_lem_1694.1), mulVec_add, mulVec_smul, core_arithmetic_eq_lem_22708 (core_arithmetic_eq_of_prime_lem_4 ch hy), core_arithmetic_eq_zero_lem_14 (core_arithmetic_eq_of_prime_lem_4 ch hy) (core_arithmetic_eq_of_prime_lem_4 ch core_arithmetic_le_lem_1694.1),
      smul_add, add_assoc]
  · rw [mulVec_add, core_arithmetic_eq_of_prime_lem_4 ch hy, core_arithmetic_eq_of_prime_lem_4 ch core_arithmetic_le_lem_1694.1]
theorem cont_has_deriv_mem_of_compact_lem {γ : ℂ → CoreArithmeticNs1920 D.n ℂ} (matrixLinearDef_936 : γ 0 = 1) (ga : ∀ s, MatrixLinearNs34 D (γ s)) (tac_step_4 : HasDerivAt (F := N.CoreArithmeticNs2252 D.n) γ (ad D.L ℂ Z) 0)
    (hx : x ∈ D.X) : ∃ c : ℂ → IsPolynomialRingsEqPred490 D.n ℂ, D.co D.y₀ x = c 0 ∧ HasDerivAt c (V D Z (D.co D.y₀ x)) 0 ∧
      ∀ O ∈ 𝓝[D.X] x, ∀ᶠ s in 𝓝 0, ∃ x' ∈ O, IsTensorLiouvilleMemPred2 D (γ s) x x' ∧ D.co D.y₀ x' = c s := by
  obtain ⟨c1, c2, -⟩ := artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx
  obtain ⟨Φ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := zmodZmodDef_10 ch artinGaloisDef_260 IsNormAbsLtPred c1 c2
  have d1 := (primeDef_224 1 (E D x)).hasFDerivAt.comp_hasDerivAt 0 tac_step_4
  have e1 : E D x = 1 * γ 0 * E D x := by rw [matrixLinearDef_936, one_mul, one_mul]
  have t1 : Tendsto (fun s => 1 * γ s * E D x) (𝓝 0) (𝓝 (E D x)) :=
    d1.continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 e1.symm))
  refine ⟨fun s => Φ (1 * γ s * E D x : CoreArithmeticNs1920 D.n ℂ), ?_, (p1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 e1).congr_deriv
    ((congrArg (fderiv ℂ Φ (E D x)) (congrArg (· * E D x) (one_mul (ad D.L ℂ Z)))).trans (p2 Z)),
    fun O hO => (t1.eventually (core_arithmetic_ne_zero_lem_70 O hO)).mono fun s r => ?_⟩
  · obtain ⟨y', -, r1, r2⟩ := (core_arithmetic_ne_zero_lem_70 _ univ_mem).self_of_nhds c1
    exact ((((artinGaloisDef_260 D).2.2 _ mvpoly_poly_coeff_le_lem_62).2.2.2 _ _ c1 c2).1 _ r1 ▸ r2).trans (congrArg Φ e1)
  · obtain ⟨x', o, r1, r2⟩ := r (matrix_linear_eq_lem_2506 (matrix_linear_eq_lem_2506 N.CoreArithmeticNs322.matrix_linear_eq_zero_lem_90 (ga s)) c1)
    rw [one_mul] at r1
    exact ⟨x', o, (polynomial_rings_mem_of_separable_val_lem ch artinGaloisDef_260 hx (ga s)).2 r1, r2⟩
theorem arithmeticAction (hx : x ∈ D.X) (a : MatrixLinearNs34 D G) (t : IsTensorLiouvilleMemPred2 D G x y) : ∃ ψ : IsPolynomialRingsEqPred490 D.n ℂ → IsPolynomialRingsEqPred490 D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
    (∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, IsTensorLiouvilleMemPred2 D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x')) ∧ ∀ Z,
      fderiv ℂ ψ (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) = V D (G *ᵥ Z) (D.co D.y₀ y) ∧
      fderiv ℂ (fun ξ => D.detDef_26 (G * D.e2 ξ) D.y₀) (D.co D.y₀ x) (V D Z (D.co D.y₀ x)) =
        (la D (G *ᵥ Z) (D.co D.y₀ y) - la D Z (D.co D.y₀ x)) * D.detDef_26 G x := by
  obtain ⟨Ψ, witt_subspace_eq_lem_336, -, matrix_linear_ne_zero_lem_334⟩ := zmodZmodDef_10 ch artinGaloisDef_260 IsNormAbsLtPred (matrix_linear_eq_lem_2506 a (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hx).1) ((polynomial_rings_mem_of_separable_val_lem ch artinGaloisDef_260 hx a).1 t)
  have combinatorics_graph_eq_lem_5482 : PolynomialRingsRingNs (coreArithmeticDef_1116 (D.co D.y₀ x)) fun ξ => G * D.e2 ξ := (PolynomialRingsRingNs.const _).mul (MatrixLinearNs2564.e2 (core_arithmetic_iff_lem_476.2 analyticAt_id))
  obtain ⟨ψ, matrix_linear_eq_lem_6810, mv⟩ : ∃ ψ : IsPolynomialRingsEqPred490 D.n ℂ → IsPolynomialRingsEqPred490 D.n ℂ, AnalyticAt ℂ ψ (D.co D.y₀ x) ∧
      ∀ O ∈ 𝓝[D.X] y, ∀ᶠ x' in 𝓝[D.X] x, ∃ y' ∈ O, IsTensorLiouvilleMemPred2 D G x' y' ∧ D.co D.y₀ y' = ψ (D.co D.y₀ x') := by
    refine ⟨_, witt_subspace_eq_lem_336.comp_of_eq combinatorics_graph_eq_lem_5482.matrix_linear_eq_lem_6810 rfl, fun O hO => ?_⟩
    filter_upwards [(combinatorics_graph_eq_lem_5482.matrix_linear_eq_lem_6810.continuousAt.tendsto.comp (tendsto_eventually_lem_40 ch hx)).eventually (matrix_linear_ne_zero_lem_334 O hO), self_mem_nhdsWithin] with x' q h
    exact (q (matrix_linear_eq_lem_2506 a (artin_galois_eq_lem_7100 ch artinGaloisDef_260 h).1)).imp fun y' r => ⟨r.1, (polynomial_rings_mem_of_separable_val_lem ch artinGaloisDef_260 h a).2 r.2.1, r.2.2⟩
  refine ⟨ψ, matrix_linear_eq_lem_6810, mv, fun Z => ?_⟩
  obtain ⟨γ, matrixLinearDef_936, ga, tac_step_4⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem Z
  have u := mul_nonsing_inv _ a.1
  have h_step_hyp_38706 : G * γ 0 * G⁻¹ = 1 := by rw [matrixLinearDef_936, mul_one, u]
  have core_arithmetic_mem_lem_514 := fun s => matrix_linear_eq_lem_2506 (matrix_linear_eq_lem_2506 a (ga s)) (matrix_linear_eq_lem_110 a u)
  have matrix_linear_prop_of_submodule_val_lem : HasDerivAt (F := N.CoreArithmeticNs2252 D.n) (fun s => (G * γ s * G⁻¹ : CoreArithmeticNs1920 D.n ℂ)) (ad D.L ℂ (G *ᵥ Z)) 0 :=
    ((primeDef_224 G G⁻¹).hasFDerivAt.comp_hasDerivAt 0 tac_step_4).congr_deriv
      (show G * ad D.L ℂ Z * G⁻¹ = _ by rw [a.2, mul_nonsing_inv_cancel_right _ _ a.1])
  obtain ⟨c, c0, cd, ce⟩ := cont_has_deriv_mem_of_compact_lem ch artinGaloisDef_260 IsNormAbsLtPred matrixLinearDef_936 ga tac_step_4 hx
  obtain ⟨c', -, h_step_hyp_36872, h_mem_hyp_3896⟩ := cont_has_deriv_mem_of_compact_lem ch artinGaloisDef_260 IsNormAbsLtPred (γ := fun s => G * γ s * G⁻¹) h_step_hyp_38706 core_arithmetic_mem_lem_514 matrix_linear_prop_of_submodule_val_lem t.1
  have m := ((artinGaloisDef_260 D).2.2 _ hx).2.2.2
  have ev : ∀ᶠ s in 𝓝 0, ψ (c s) = c' s ∧
      D.detDef_26 (G * D.e2 (c s)) D.y₀ * D.detDef_26 (γ s) x = D.detDef_26 (G * γ s * G⁻¹) y * D.detDef_26 G x := by
    filter_upwards [ce _ (mv _ univ_mem), h_mem_hyp_3896 _ univ_mem] with s ⟨x', ⟨y', _, s1, s2⟩, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ ⟨y'', _, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩
    have val_mem_lem_44 := ((m _ _ a t).2.1 _ _ (core_arithmetic_mem_lem_514 s)).1 witt_subspace_le_lem_560
    rw [nonsing_inv_mul_cancel_right _ _ a.1] at val_mem_lem_44
    rw [← witt_subspace_eq_lem_3180, ← s2, ← core_arithmetic_eq_lem_5898, ← core_arithmetic_eq_lem_23220, ← core_arithmetic_eq_lem_25450 ch artinGaloisDef_260 hx (ga s) witt_subspace_eq_lem_2272, ← core_arithmetic_eq_lem_25450 ch artinGaloisDef_260 hx a t, nonsing_inv_mul_cancel_right _ _ a.1,
      (m _ _ (matrix_linear_eq_lem_2506 a (ga s)) val_mem_lem_44).1 y' (((m _ _ (ga s) witt_subspace_eq_lem_2272).2.1 _ _ a).1 s1)]
    exact ⟨rfl, rfl⟩
  refine ⟨(matrix_linear_eq_lem_6810.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).unique
    (h_step_hyp_36872.congr_of_eventuallyEq (ev.mono fun _ h => h.1)), ?_⟩
  have := ((((core_arithmetic_eq_lem_16368 combinatorics_graph_eq_lem_5482 D.y₀).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 cd c0).fun_mul
    (has_deriv_eq_lem_94 ch artinGaloisDef_260 matrixLinearDef_936 tac_step_4 hx)).unique (((has_deriv_eq_lem_94 ch artinGaloisDef_260 (γ := fun s => G * γ s * G⁻¹) h_step_hyp_38706 matrix_linear_prop_of_submodule_val_lem t.1).mul_const
      (D.detDef_26 G x)).congr_of_eventuallyEq (ev.mono fun _ h => h.2)))
  simp only [Function.comp_apply, ← c0, ← core_arithmetic_eq_lem_23220] at this
  rw [matrixLinearDef_936, core_arithmetic_eq_lem_21562 ch artinGaloisDef_260 hx] at this
  linear_combination this

end PureShimura.MatrixLinearNs826.CoreArithmeticNs1408
