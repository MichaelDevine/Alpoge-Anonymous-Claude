import Proofs.MatrixLinear.PMatrixLinearEqPart6
import Proofs.ComplexAnalytic.AbAbsLe1194
import Proofs.MatrixLinear.MatrixLinearNs1796MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.P
open Matrix Finset Complex Filter Topology PureShimura.L
open MatrixLinearNs826 (CoreArithmeticNs812 IsMatrixLinearEventuallyPred26)
open MatrixLinearNs826.Ab (complex_analytic_iff_lem_56 poly_iff_lem_26)
open ComplexAnalyticNs6.WittSubspaceNs1056 (matrix_eq_lem_818 core_arithmetic_mem_lem_1142 core_arithmetic_mem_lem_1270)
open scoped ComplexOrder
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {x : IsPolynomialRingsEqPred490 D.n ℂ}

theorem matrix_exists_lem_82 (Z a : IsPolynomialRingsEqPred490 D.n ℂ) : star (ad D.L ℂ Z *ᵥ a) = ad D.L ℂ (star Z) *ᵥ star a :=
  (sum_eq_lem_322 (starRingEnd ℂ) _ a).trans (congrArg (· *ᵥ _) (matrix_sum_eq_lem_132 _ Z))
theorem core_arithmetic_eq_lem_2556 (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : IsPolynomialRingsEqPred490 D.n ℂ) : star (D.artinGaloisDef_152 y *ᵥ a) = D.artinGaloisDef_152 y *ᵥ star a := by rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_exists_lem_82, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_590]
theorem core_arithmetic_eq_lem_22990 (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : IsPolynomialRingsEqPred490 D.n ℂ) : star (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ a) = D.pm y *ᵥ star a := by
  simp only [core_arithmetic_mem_lem_1142, matrix_eq_lem_818, star_neg, star_smul, star_add, core_arithmetic_eq_lem_2556, star_inv₀, star_ofNat, RCLike.star_def, conj_I, map_inv₀, map_ofNat]
  module
theorem core_arithmetic_eq_lem_14418 (Z a : IsPolynomialRingsEqPred490 D.n ℂ) : star (D.e2 Z *ᵥ a) = D.e2 (star Z) *ᵥ star a := by
  simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, star_add, star_smul, matrix_exists_lem_82, star_inv₀, star_ofNat]
theorem core_arithmetic_eq_zero_lem_466 (h : MatrixLinearNs650 D x) : MatrixLinearNs650 D (star x) := fun y hy => by rw [← core_arithmetic_eq_lem_2556, h y hy, star_zero]
theorem core_arithmetic_eq_zero_lem_792 (h : MatrixLinearNs650 D x) (e : star x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ x = 0) : x = 0 := by_contra fun z => by
  have := (artin_galois_lt_lem_414 D.mem.2).dotProduct_mulVec_pos z
  have q : ofRealHom.mapMatrix (D.exp_norm_exists_lem_6 D.y₀) = -(matrix_linear_mem_lem_2370 D.L ℂ * (1 + (D.artinGaloisDef_152 D.y₀ ^ 2 + D.artinGaloisDef_152 D.y₀ ^ 2))) := by
    rw [PolynomialRingsNs280.exp_norm_exists_lem_6, two_smul, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, matrix_linear_mem_lem_940]
    simp only [map_neg, map_mul, map_add, map_one, map_pow]; rfl
  replace this := this.trans_eq (congrArg (star x ⬝ᵥ · *ᵥ x) q)
  simp [neg_mulVec, ← mulVec_mulVec, add_mulVec, sq, h _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, e] at this

theorem artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20 := fun D x h => by
  obtain ⟨e, matrix_linear_eq_lem_2184⟩ := MatrixLinearNs826.MatrixLinearNs1796.ex D
  have k : ∀ x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) → MatrixLinearNs650 D x := fun x h y hy => by
    have := MatrixLinearNs826.MatrixLinearNs1796.polyIdealPrimeDef matrix_linear_eq_lem_2184 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (neg_ne_zero.2 I_ne_zero) MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_1326 (fun w m => m.self_of_nhdsWithin CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62) x
      (eventually_mem_nhdsWithin.mono fun z m => by
        have := h z m
        rw [matrix_eq_lem_818, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
        exact (congrArg (· + _) (neg_smul I _)).trans (neg_add_eq_zero.2 this))
    rw [PolynomialRingsNs280.artinGaloisDef_152, ← MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_mem_lem_260 matrix_linear_eq_lem_2184 hy, ← ((MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_eq_lem_10350 D e matrix_linear_eq_lem_2184).2.1 _).2, ← mulVec_mulVec, this, mulVec_zero]
  exact h.elim (k x) fun h => star_star x ▸ core_arithmetic_eq_zero_lem_466 (k _ fun y hy => by rw [← core_arithmetic_eq_lem_22990, h y hy, star_zero])

theorem mvpolyPolyDef_574 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (h : y ∈ D.X) {f : MatrixLinearNs826.IsMatrixDetPrimeExistsPred2 D} (a : IsMatrixLinearEventuallyPred26 D f y) : ContinuousWithinAt f D.X y :=
  (((complex_analytic_iff_lem_56 c h).1 a).continuousAt.comp_continuousWithinAt (c.matrix_linear_eq_lem_6810.2 y h)).congr
    (fun x e => congrArg f (c.bij.2 x e).2.1.symm) (congrArg f (c.bij.2 y h).2.1.symm)
theorem convexMeasureDef_24 (abs_subset_lem : F.IsAbsMemPred16) {f : MatrixLinearNs826.IsMatrixDetPrimeExistsPred2 D} (h : ∀ᶠ x in 𝓝[D.X] y, ContinuousWithinAt f D.X x ∧ (D.CombinatoricsGraphNs366 x → f x = 0)) :
    ∀ᶠ x in 𝓝[D.X] y, f x = 0 := ((eventually_eventually_nhdsWithin.2 h).and self_mem_nhdsWithin).mono fun x ⟨e, m⟩ => by
  have := mem_closure_iff_nhdsWithin_neBot.1 ((abs_subset_lem D).2.2 ⊤ x ⟨m, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩)
  have s : {x' ∈ D.submoduleAbsDef ⊤ x | D.CombinatoricsGraphNs366 x'} ⊆ D.X := fun _ p => p.1.1
  exact tendsto_nhds_unique_of_eventuallyEq ((e.self_of_nhdsWithin m).1.mono s) tendsto_const_nhds
    (((e.filter_mono (nhdsWithin_mono _ s)).and self_mem_nhdsWithin).mono fun z p => p.1.2 p.2.2)

theorem core_arithmetic_eventually_lem_14 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (abs_subset_lem : F.IsAbsMemPred16) (core_arithmetic_eq_lem_16174 : IsMvpolyPolyDerivIffPred2) : IsMatrixLinearEventuallyPred14 := fun D K μ r k y hy o h => by
  have e1 : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ ∀ k, r k ∈ μ.O x :=
    .and self_mem_nhdsWithin (eventually_all.2 fun k => ((μ.hom y hy).2.2.2 _ (o k)).2.2.1)
  have cp : Continuous D.pm := (((CombinatoricsGraphNs1064.P.cont_eq_lem_186.comp CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_11858).const_smul I).sub ((CombinatoricsGraphNs1064.P.cont_eq_lem_186.comp CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_11858).pow 2)).const_smul (2 : ℂ)⁻¹
  have e2 := eventually_all.2 fun j => convexMeasureDef_24 abs_subset_lem (f := fun x => ((μ.val x ∘ r) ᵥ* D.pm x) j) ((e1.and h).mono fun x p =>
    ⟨tendsto_finset_sum univ fun k _ => (mvpolyPolyDef_574 K.toComplexAnalyticNs30 p.1.1 ((μ.hom x p.1.1).2.2.2 _ (p.1.2 k)).2.2.2.1).mul
      (cp.matrix_elem k j).continuousWithinAt, fun m => congrFun (p.2 m) j⟩)
  refine funext fun j => ((μ.hom y hy).2.2.2 _ (o j)).2.2.2.2.1 ((e1.and (eventually_eventually_nhdsWithin.2 e2)).mono
    fun x ⟨⟨m, o⟩, e⟩ => congrFun (?_ : μ.val x ∘ r = 0) j)
  have q : ∀ z, ∀ x' ∈ D.X, D.e2 (K.B.map star *ᵥ star (K.cd x')) *ᵥ star z = star (CombinatoricsGraphNs1064.P.E D x' *ᵥ z) := fun z x' p => by
    rw [core_arithmetic_eq_lem_14418, ← (K.bij.2 x' p).2.2]
    exact congrArg (D.e2 · *ᵥ _) (sum_eq_lem_322 (starRingEnd ℂ) _ _).symm
  have z := fun z => core_arithmetic_eq_lem_16174 _ _ (fun v => μ.val (K.pt v) ∘ r) (fun u => D.e2 (K.B.map star *ᵥ u) *ᵥ star (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ z)) (K.cd x)
    (AnalyticAt.pi fun k => (complex_analytic_iff_lem_56 K.toComplexAnalyticNs30 m).1 ((μ.hom x m).2.2.2 _ (o k)).2.2.2.1)
    (fun u => have a : ComplexAnalyticNs6.ComplexAnalyticNs144.ComplexAnalyticNs176 ℂ (fun u => ad D.L ℂ (K.B.map star *ᵥ u)) u := .ad D.L (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 (K.B.map star).mulVecLin u)
      ((((ComplexAnalyticNs6.ComplexAnalyticNs144.ComplexAnalyticNs176.const 1).add a).add (a.cont_measurable_norm_eq_lem.smul (2 : ℂ)⁻¹)).matrix_linear_eq_lem_120 analyticAt_const).differentiableAt)
    ((((poly_iff_lem_26 K.toComplexAnalyticNs30 m).1 e).and (K.op.1.eventually_mem (K.bij.2 x m).1)).mono fun v p => by
      have := q (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ z) _ (K.bij.1 v p.2).1
      rw [(K.bij.1 v p.2).2] at this
      beta_reduce
      rw [this, mulVec_mulVec, ← (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_278 ch artinGaloisDef_260 (K.bij.1 v p.2).1).a, ← mulVec_mulVec, core_arithmetic_eq_lem_22990, dotProduct_mulVec,
        funext p.1]
      exact zero_dotProduct _)
  simp only [(K.bij.2 x m).2.1] at z
  have k' : ∀ W, MatrixLinearNs650 D W → (μ.val x ∘ r) ⬝ᵥ W = 0 := fun W p => (PolynomialRingsNs1928.core_arithmetic_prop_lem_8 m (fun i => PolynomialRingsNs1928.mul m ⟨o i, rfl⟩ (PolynomialRingsNs1928.const m (W i)))
    univ).2.symm.trans ((congrArg _ (k W p)).trans (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 m).2)
  obtain ⟨W, hW⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (CombinatoricsGraphNs1064.P.det_eq_lem_170 (D := D))) (μ.val x ∘ r)
  simp only [← hW, ← dotProduct_mulVec] at z k' ⊢
  have w : MatrixLinearNs650 D W := artin_galois_le_of_submodule_sum_lem D W (.inr fun x' p => eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero _ fun u => by
    have i := CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_278 ch artinGaloisDef_260 p
    have := z ((CombinatoricsGraphNs1064.P.E D x')⁻¹ *ᵥ D.mvpoly_poly_coeff_ne_zero_lem x' *ᵥ star u) (star (K.cd x'))
    rw [q _ _ p, mulVec_mulVec (star u), mulVec_mulVec, mulVec_mulVec, mul_assoc, i.b, mul_nonsing_inv_cancel_left _ _ i.u,
      core_arithmetic_eq_lem_22990, star_star, ← toBilin'_apply'] at this
    rw [← dotProduct_mulVec, ← toBilin'_apply']
    exact (ComplexAnalyticNs6.ComplexAnalyticNs104.complex_analytic_eq_lem_216 x' W u).symm.trans this))
  rw [core_arithmetic_eq_zero_lem_792 w ((matrix_linear_eq_lem_2948 _ _).trans (k' _ (core_arithmetic_eq_zero_lem_466 w))), zero_vecMul]

end PureShimura.MatrixLinearNs2048.P
