import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2

namespace CoreArithmeticNs2522.AbelianHeightsNs4.PolynomialRingsNs180

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix PolynomialRingsNs1366

variable {g k m q q' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ : Γ}
  {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ} {ι : Type} [Fintype ι] {Φ Φ' : ι → V (Fin g) → ℂ}

theorem polynomial_rings_exists_lem_716 (X : PolynomialRingsNs1366 g k Γ) (z : Fin g → ℂ) : ∃ x, convex_measure_exists_lem_240 X.Ω x = z := by
  obtain ⟨R, hR⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  exact ⟨R.symm z, by rw [← hR]; exact R.apply_symm_apply z⟩

theorem matrix_linear_eq_of_matrix_lem_232 (X : PolynomialRingsNs1366 g k Γ) (x y : V (Fin g)) : convex_measure_exists_lem_240 X.Ω (x - y) = convex_measure_exists_lem_240 X.Ω x - convex_measure_exists_lem_240 X.Ω y := by
  obtain ⟨R, hR⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  rw [← hR, map_sub]

theorem polynomial_rings_eq_lem_1254 (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (convex_measure_exists_lem_240 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) (z : Fin g → ℂ) :
    C *ᵥ (D *ᵥ f z) = f z := by
  obtain ⟨x, rfl⟩ := polynomial_rings_exists_lem_716 X z
  obtain ⟨κ, inf_place_fld_8, e⟩ := hκ x
  have := hC x
  rw [hD, e, mulVec_smul, mulVec_smul] at this
  exact (smul_right_injective _ inf_place_fld_8 this).symm

theorem polynomial_rings_ne_zero_lem_254 (q : ℕ) {l : PolynomialRingsStruct384 (Fin g)} (hl : l ∈ X.lattice) (x : V (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ F, MatrixLinearNs1424 X.Ω X.lattice q F → F (x + linear_recurrence_eq_of_computable_lem l) = e * F x := by
  refine ⟨(ex ((q : ℝ) * sym (linear_recurrence_eq_of_computable_lem l) x))⁻¹, inv_ne_zero (matrix_linear_ne_zero_lem_362 _), fun F h => ?_⟩
  have := congrFun (h.2 l hl) x
  rw [mvpoly_poly_eq_lem_4] at this
  rw [← this, ← mul_assoc, inv_mul_cancel₀ (matrix_linear_ne_zero_lem_362 _), one_mul]

omit [Fintype ι] in
theorem polynomial_rings_exists_lem_344 (hψ' : ∀ j, MatrixLinearNs1424 X.Ω X.lattice q (ψ' j))
    (h_step_hyp_31174 : ∀ j, CoreArithmeticNs1308 σ.1 (X.action σ) (ψ j) (ψ' j)) (h_step_hyp_48670 : ∀ i, MatrixLinearNs1424 X.Ω X.lattice q' (Φ' i))
    (h_step_hyp_57142 : ∀ i, CoreArithmeticNs1308 σ.1 (X.action σ) (Φ i) (Φ' i)) (a : PolynomialRingsStruct384 (Fin g)) :
    ∃ a', (∀ j, σ.1 (ψ j (linear_recurrence_eq_of_computable_lem a)) = ψ' j (linear_recurrence_eq_of_computable_lem a')) ∧ ∀ i, σ.1 (Φ i (linear_recurrence_eq_of_computable_lem a)) = Φ' i (linear_recurrence_eq_of_computable_lem a') := by
  obtain ⟨n, n₀, ha⟩ := X.abs_ne_zero_of_finrank_lem a
  obtain ⟨a', h⟩ := X.polynomial_rings_exists_lem_268 σ (n := 2 * n) (by positivity) a
  exact ⟨a', fun j => core_arithmetic_eq_lem_3816 (hψ' j) (h_step_hyp_31174 j) n₀ ha h, fun i => core_arithmetic_eq_lem_3816 (h_step_hyp_48670 i) (h_step_hyp_57142 i) n₀ ha h⟩

omit [Fintype ι] in
theorem complex_analytic_eq_of_mvpoly_poly_lem (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (convex_measure_exists_lem_240 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) {φ : ι → (Fin g → ℂ) → ℂ}
    (h_step_hyp_38766 : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 X.Ω a)) * φ i (convex_measure_exists_lem_240 X.Ω a)) (x : V (Fin g)) :
    ∃ s : ℂ, s ≠ 0 ∧ (fun p : Fin m × ι => ψ' p.1 x * Φ' p.2 x) =
      s • fun p => (D *ᵥ f (convex_measure_exists_lem_240 X.Ω x)) p.1 * φ p.2 (convex_measure_exists_lem_240 X.Ω x) := by
  obtain ⟨κ, inf_place_fld_8, e⟩ := hκ x
  refine ⟨κ * ex (((q' : ℝ) : ℂ) * (artinGaloisDef_132 x.1 ⬝ᵥ convex_measure_exists_lem_240 X.Ω x)), mul_ne_zero inf_place_fld_8 (matrix_linear_ne_zero_lem_362 _), funext fun p => ?_⟩
  have h₁ : ψ' p.1 x = κ * (D *ᵥ f (convex_measure_exists_lem_240 X.Ω x)) p.1 := by
    have := congrFun (hD x) p.1
    rw [e, mulVec_smul] at this
    exact this
  rw [Pi.smul_apply, h₁, h_step_hyp_38766, smul_eq_mul]
  ring

theorem cone_2 (E : ComplexAnalyticNs28 f Λ) (hΛ : ∀ a, convex_measure_exists_lem_240 X.Ω a ∈ Λ ↔ a ∈ X.matrixMatrixDef_12)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (convex_measure_exists_lem_240 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ' : ∀ j, MatrixLinearNs1424 X.Ω X.lattice q (ψ' j)) (h_step_hyp_48670 : ∀ i, MatrixLinearNs1424 X.Ω X.lattice q' (Φ' i))
    (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) {φ : ι → (Fin g → ℂ) → ℂ} (hφ : ∀ i, Differentiable ℂ (φ i))
    (h_step_hyp_38766 : ∀ i a, Φ' i a = ex (((q' : ℝ) : ℂ) * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 X.Ω a)) * φ i (convex_measure_exists_lem_240 X.Ω a)) :
    Cone Set.univ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z := by
  obtain ⟨R, hR⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  have core_arithmetic_eq_zero_lem_70 (z : Fin g → ℂ) : convex_measure_exists_lem_240 X.Ω (R.symm z) = z := by rw [← hR]; exact R.apply_symm_apply z
  have MatrixLinearNs1104 := polynomial_rings_eq_lem_1254 hκ hD hC
  let abelianHeightsDef_396 : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap D.mulVecLin
  let ConvexMeasureGenNs : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap C.mulVecLin
  have h_eq_hyp_2880 (v) : abelianHeightsDef_396 v = D *ᵥ v := by simp [abelianHeightsDef_396]
  have h_eq_hyp_8630 (v) : ConvexMeasureGenNs v = C *ᵥ v := by simp [ConvexMeasureGenNs]
  have h_deriv_eq_hyp_28 (u) : HasFDerivAt (fun z => D *ᵥ f z) (abelianHeightsDef_396.comp (fderiv ℂ f u)) u := by
    have := abelianHeightsDef_396.hasFDerivAt.comp u (E.differentiable u).hasFDerivAt
    simpa only [Function.comp_def, h_eq_hyp_2880] using this
  have PolynomialRingsNs1028 : Differentiable ℂ fun z => D *ᵥ f z := fun u => (h_deriv_eq_hyp_28 u).differentiableAt
  have polynomial_rings_eq_lem_3844 : Differentiable ℂ fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z :=
    differentiable_pi.2 fun p => (differentiable_pi.1 PolynomialRingsNs1028 p.1).mul (hφ p.2)
  have h_ne_zero_hyp_8 (z) : D *ᵥ f z ≠ 0 := fun o => E.ne_zero z (by rw [← MatrixLinearNs1104 z, o, mulVec_zero])
  have φ₀ (z) : ∃ i, φ i z ≠ 0 := by
    obtain ⟨i, hi⟩ := ne' (R.symm z)
    refine ⟨i, fun o => hi ?_⟩
    rw [h_step_hyp_38766, core_arithmetic_eq_zero_lem_70, o, mul_zero]
  refine ⟨isOpen_univ, isPreconnected_univ, analytic_prop_of_diff_on_diff_lem_2 isOpen_univ polynomial_rings_eq_lem_3844.differentiableOn,
    fun z _ o => ?_, ?_, fun u _ t c ht => ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 (h_ne_zero_hyp_8 z)
    obtain ⟨i, hi⟩ := φ₀ z
    exact mul_ne_zero hj hi (congrFun o (j, i))
  · obtain ⟨K, hK, cover⟩ := E.compact
    refine ⟨K, hK, Set.subset_univ _, fun z _ => ?_⟩
    obtain ⟨w, hw, hzw⟩ := cover z
    have mem : R.symm z - R.symm w ∈ X.matrixMatrixDef_12 := (hΛ _).1 (by rwa [matrix_linear_eq_of_matrix_lem_232, core_arithmetic_eq_zero_lem_70, core_arithmetic_eq_zero_lem_70])
    obtain ⟨l, hl, el⟩ := PolynomialRingsNs1366.matrix_iff_lem_8.1 mem
    have complexAnalyticDef_58 : R.symm z = R.symm w + linear_recurrence_eq_of_computable_lem l := by rw [el]; abel
    obtain ⟨e₁, -, h₁⟩ := polynomial_rings_ne_zero_lem_254 q hl (R.symm w)
    obtain ⟨e₂, -, h₂⟩ := polynomial_rings_ne_zero_lem_254 q' hl (R.symm w)
    obtain ⟨s, s₀, hs⟩ := complex_analytic_eq_of_mvpoly_poly_lem hκ hD h_step_hyp_38766 (R.symm z)
    obtain ⟨t, -, ht⟩ := complex_analytic_eq_of_mvpoly_poly_lem hκ hD h_step_hyp_38766 (R.symm w)
    rw [core_arithmetic_eq_zero_lem_70] at hs ht
    refine ⟨w, hw, s⁻¹ * (e₁ * e₂) * t, funext fun p => ?_⟩
    have a₁ := congrFun hs p
    have a₂ := congrFun ht p
    simp only [Pi.smul_apply, smul_eq_mul] at a₁ a₂ ⊢
    rw [complexAnalyticDef_58, h₁ _ (hψ' _), h₂ _ (h_step_hyp_48670 _)] at a₁
    have a₃ : (D *ᵥ f z) p.1 * φ p.2 z = s⁻¹ * (e₁ * ψ' p.1 (R.symm w) * (e₂ * Φ' p.2 (R.symm w))) := by
      rw [a₁, inv_mul_cancel_left₀ s₀]
    rw [a₃]
    linear_combination (s⁻¹ * e₁ * e₂) * a₂
  · obtain ⟨i₀, hi₀⟩ := φ₀ u
    have d₁ : HasFDerivAt (fun z (p : Fin m × ι) => (D *ᵥ f z) p.1 * φ p.2 z) (fderiv ℂ _ u) u :=
      (polynomial_rings_eq_lem_3844 u).hasFDerivAt
    have key (j) : (D *ᵥ fderiv ℂ f u t) j * φ i₀ u + (D *ᵥ f u) j * fderiv ℂ (φ i₀) u t =
        c * ((D *ᵥ f u) j * φ i₀ u) := by
      have a := hasFDerivAt_pi'.1 d₁ (j, i₀)
      have b := ((ContinuousLinearMap.proj j).hasFDerivAt.comp u (h_deriv_eq_hyp_28 u)).mul ((hφ i₀) u).hasFDerivAt
      have := congrArg (· t) (a.unique b)
      have h := congrFun ht (j, i₀)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, _root_.add_apply,
        _root_.smul_apply, smul_eq_mul, h_eq_hyp_2880, Function.comp_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [this] at h
      linear_combination h
    have e : D *ᵥ fderiv ℂ f u t = ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) • D *ᵥ f u := by
      funext j
      have := key j
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination this
    have d₂ : HasFDerivAt f (ConvexMeasureGenNs.comp (abelianHeightsDef_396.comp (fderiv ℂ f u))) u := by
      have := ConvexMeasureGenNs.hasFDerivAt.comp u (h_deriv_eq_hyp_28 u)
      simpa only [Function.comp_def, h_eq_hyp_8630, MatrixLinearNs1104] using this
    refine E.deriv_eq_zero_fld u t ((c * φ i₀ u - fderiv ℂ (φ i₀) u t) / φ i₀ u) ?_
    rw [(E.differentiable u).hasFDerivAt.unique d₂]
    simp only [ContinuousLinearMap.comp_apply, h_eq_hyp_8630, h_eq_hyp_2880, e, mulVec_smul, MatrixLinearNs1104]

theorem mvpoly_poly_ne_zero_lem_8 (E : ComplexAnalyticNs28 f Λ) (hΛ : ∀ a, convex_measure_exists_lem_240 X.Ω a ∈ Λ ↔ a ∈ X.matrixMatrixDef_12)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (convex_measure_exists_lem_240 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, MatrixLinearNs1424 X.Ω X.lattice q (ψ j)) (hψ' : ∀ j, MatrixLinearNs1424 X.Ω X.lattice q (ψ' j))
    (h_step_hyp_31174 : ∀ j, CoreArithmeticNs1308 σ.1 (X.action σ) (ψ j) (ψ' j))
    (hΦ : ∀ i, MatrixLinearNs1424 X.Ω X.lattice q' (Φ i)) (h_step_hyp_48670 : ∀ i, MatrixLinearNs1424 X.Ω X.lattice q' (Φ' i))
    (h_step_hyp_57142 : ∀ i, CoreArithmeticNs1308 σ.1 (X.action σ) (Φ i) (Φ' i)) (ne' : ∀ x, ∃ i, Φ' i x ≠ 0) (a : V (Fin g)) :
    ∃ u c, ∀ j i, σ.1 (ψ j a * Φ i a) = c * (ψ' j u * Φ' i u) := by
  choose φ hφ h_step_hyp_38766 using fun i => (h_step_hyp_48670 i).1
  have K := cone_2 E hΛ hκ hD hC hψ' h_step_hyp_48670 ne' hφ h_step_hyp_38766
  by_cases v₀ : (fun p : Fin m × ι => σ.1 (ψ p.1 a * Φ p.2 a)) = 0
  · exact ⟨0, 0, fun j i => by simpa using congrFun v₀ (j, i)⟩
  obtain ⟨z, -, c, hc⟩ := K.complex_analytic_iff_of_mvpoly_poly_lem_6 v₀ fun P hP => by
    let H : V (Fin g) → ℂ := fun x =>
      MvPolynomial.eval (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x) (P.map (σ.1.symm : ℂ →+* ℂ))
    have key (x) : σ.1 (H x) = MvPolynomial.eval (fun p : Fin m × ι => σ.1 (ψ p.1 x * Φ p.2 x)) P := by
      have e : (σ.1 : ℂ →+* ℂ).comp (σ.1.symm : ℂ →+* ℂ) = RingHom.id ℂ := by ext; simp
      have := MvPolynomial.hom_eval₂ P (σ.1.symm : ℂ →+* ℂ) (σ.1 : ℂ →+* ℂ)
        (fun p : Fin m × ι => ψ p.1 x * Φ p.2 x)
      rw [e] at this
      simpa [H, MvPolynomial.eval_map] using this
    have Hc : Continuous H := (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun p => (hψ p.1).1.cont_eq_lem_16.mul (hΦ p.2).1.cont_eq_lem_16)
    have H₀ : H = 0 := Hc.ext_on abs_eq_lem_938 continuous_zero fun x hx => (matrix_linear_exists_lem_1302 hx).elim fun b e => by
      rw [← e]
      obtain ⟨b', h₁, h₂⟩ := polynomial_rings_exists_lem_344 hψ' h_step_hyp_31174 h_step_hyp_48670 h_step_hyp_57142 b
      obtain ⟨s, -, hs⟩ := complex_analytic_eq_of_mvpoly_poly_lem hκ hD h_step_hyp_38766 (linear_recurrence_eq_of_computable_lem b')
      refine σ.1.injective ?_
      rw [key, Pi.zero_apply, map_zero]
      have : (fun p : Fin m × ι => σ.1 (ψ p.1 (linear_recurrence_eq_of_computable_lem b) * Φ p.2 (linear_recurrence_eq_of_computable_lem b))) =
          s • fun p => (D *ᵥ f (convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem b'))) p.1 * φ p.2 (convex_measure_exists_lem_240 X.Ω (linear_recurrence_eq_of_computable_lem b')) := by
        rw [← hs]
        funext p
        rw [map_mul, h₁, h₂]
      rw [this]
      exact hP _ trivial s
    have := key a
    rw [H₀, Pi.zero_apply, map_zero] at this
    exact this.symm
  obtain ⟨u, rfl⟩ := polynomial_rings_exists_lem_716 X z
  obtain ⟨s, s₀, hs⟩ := complex_analytic_eq_of_mvpoly_poly_lem hκ hD h_step_hyp_38766 u
  refine ⟨u, c * s⁻¹, fun j i => ?_⟩
  have e₁ := congrFun hc (j, i)
  have e₂ := congrFun hs (j, i)
  simp only [Pi.smul_apply, smul_eq_mul] at e₁ e₂
  rw [e₁, e₂]
  field_simp

theorem polynomial_rings_mem_lem_206 (E : ComplexAnalyticNs28 f Λ) (hΛ : ∀ a, convex_measure_exists_lem_240 X.Ω a ∈ Λ ↔ a ∈ X.matrixMatrixDef_12)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (convex_measure_exists_lem_240 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x)) {u u' : V (Fin g)} {c c' : ℂ}
    (c₀ : c ≠ 0) (h : c • (ψ' · u) = c' • (ψ' · u')) : u - u' ∈ X.matrixMatrixDef_12 := by
  obtain ⟨κ, inf_place_fld_8, e⟩ := hκ u
  obtain ⟨κ', -, e'⟩ := hκ u'
  have := congrArg (C *ᵥ ·) h
  simp only [hD, e, e', mulVec_smul, polynomial_rings_eq_lem_1254 hκ hD hC] at this
  rw [smul_smul, smul_smul] at this
  refine (hΛ _).1 ?_
  rw [matrix_linear_eq_of_matrix_lem_232]
  refine (E.fibre _ _).1 ⟨(c * κ)⁻¹ * (c' * κ'), ?_⟩
  rw [mul_smul, ← this, ← mul_smul, inv_mul_cancel₀ (mul_ne_zero c₀ inf_place_fld_8), one_smul]

end CoreArithmeticNs2522.AbelianHeightsNs4.PolynomialRingsNs180
