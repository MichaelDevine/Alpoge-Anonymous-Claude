import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.BinaryPolynomial.ProjectiveVarieties
open Filter Topology MvPolynomial

variable {n : ℕ} (K : Subfield ℂ) (a : Fin n → ℂ)

abbrev MatrixLinearNs718 (n : ℕ) (K : Subfield ℂ) := FractionRing (MvPolynomial (Fin n) K)

def coreArithmeticDef_570 (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : ℂ := eval₂ K.subtype (fun i => a i + w i) p

def mvpolyPolyDef_1230 (w : Fin n → ℂ) : MvPolynomial (Fin n) K →+* ℂ := eval₂Hom K.subtype (fun i => a i + w i)

theorem mvpoly_poly_eq_lem_1762 (w : Fin n → ℂ) (p : MvPolynomial (Fin n) K) : mvpolyPolyDef_1230 K a w p = coreArithmeticDef_570 K a p w := rfl

theorem mvpoly_poly_cont_eq_lem_14 (p : MvPolynomial (Fin n) K) : coreArithmeticDef_570 K a p 0 = aeval a p := by
  show eval₂ K.subtype (fun i => a i + 0) p = eval₂ (algebraMap K ℂ) a p
  simp only [add_zero]; rfl

theorem cont_eq_of_mvpoly_poly_lem_16 (p : MvPolynomial (Fin n) K) : Continuous (coreArithmeticDef_570 K a p) := by
  have e : coreArithmeticDef_570 K a p = (fun v => eval v (map K.subtype p)) ∘ (fun w => a + w) := by
    funext w; simp only [Function.comp, eval_map]; rfl
  rw [e]; exact (continuous_eval _).comp (continuous_const.add continuous_id)

theorem mvpoly_poly_abs_eq_lem_68 (p : MvPolynomial (Fin n) K) (w : Fin n → ℂ) : AnalyticAt ℂ (coreArithmeticDef_570 K a p) w := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : coreArithmeticDef_570 K a (C c) = fun _ => (c : ℂ) := funext fun w => by simp [coreArithmeticDef_570]
    rw [e]; exact analyticAt_const
  | add p q hp hq =>
    have e : coreArithmeticDef_570 K a (p + q) = fun w => coreArithmeticDef_570 K a p w + coreArithmeticDef_570 K a q w := funext fun w => by simp [coreArithmeticDef_570]
    rw [e]; exact hp.add hq
  | mul_X p i hp =>
    have e : coreArithmeticDef_570 K a (p * X i) = fun w => coreArithmeticDef_570 K a p w * (a i + w i) := funext fun w => by simp [coreArithmeticDef_570]
    rw [e]
    exact hp.mul (analyticAt_const.add ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt w))

def matrixLinearDef_252 : MvPolynomial (Fin n) K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => mvpolyPolyDef_1230 K a w)

theorem mvpoly_poly_ne_zero_lem_276 (p : MvPolynomial (Fin n) K) : matrixLinearDef_252 K a p = ((coreArithmeticDef_570 K a p : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) := rfl

variable {K a}

theorem mvpoly_poly_ne_zero_lem_74 (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : coreArithmeticDef_570 K a p 0 ≠ 0 := by
  rw [mvpoly_poly_cont_eq_lem_14]; intro h; exact hp (hind (by rw [h, map_zero]))

theorem artin_galois_eventually_of_mvpoly_poly_lem_10 (hind : AlgebraicIndependent K a) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) : IsUnit (matrixLinearDef_252 K a p) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), coreArithmeticDef_570 K a p w ≠ 0 := (cont_eq_of_mvpoly_poly_lem_16 K a p).continuousAt.eventually_ne (mvpoly_poly_ne_zero_lem_74 hind hp)
  refine isUnit_iff_exists_inv.2 ⟨((fun w => (coreArithmeticDef_570 K a p w)⁻¹ : (Fin n → ℂ) → ℂ) : Germ _ ℂ), ?_⟩
  rw [mvpoly_poly_ne_zero_lem_276, ← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with w hw
  simp [hw]

def spec (hind : AlgebraicIndependent K a) : MatrixLinearNs718 n K →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) K)) (g := matrixLinearDef_252 K a)
    fun y => artin_galois_eventually_of_mvpoly_poly_lem_10 hind (nonZeroDivisors.ne_zero y.2)

theorem artin_galois_eq_of_mvpoly_poly_lem_200 (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    spec hind (algebraMap _ _ p) = matrixLinearDef_252 K a p := IsLocalization.lift_eq _ _

def IsSuppAbsLePred (hind : AlgebraicIndependent K a) : MatrixLinearNs718 n K →+* ℂ :=
  (IntermediateField.val _).toRingHom.comp hind.aevalEquivField.toRingEquiv.toRingHom

theorem artin_galois_eq_of_mvpoly_poly_lem_182 (hind : AlgebraicIndependent K a) (p : MvPolynomial (Fin n) K) :
    IsSuppAbsLePred hind (algebraMap _ _ p) = aeval a p := hind.aevalEquivField_algebraMap_apply_coe p

theorem rep (hind : AlgebraicIndependent K a) (t : MatrixLinearNs718 n K) :
    ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = IsSuppAbsLePred hind t ∧ spec hind t = ↑f := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) t
  have hs : (s : MvPolynomial (Fin n) K) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have h0 := mvpoly_poly_ne_zero_lem_74 hind hs
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := (cont_eq_of_mvpoly_poly_lem_16 K a s).continuousAt.eventually_ne h0
  have key := IsLocalization.mk'_spec (MatrixLinearNs718 n K) p s
  refine ⟨fun w => coreArithmeticDef_570 K a p w / coreArithmeticDef_570 K a s w, (mvpoly_poly_abs_eq_lem_68 K a p 0).div (mvpoly_poly_abs_eq_lem_68 K a s 0) h0, ?_, ?_⟩
  · have h1 := congrArg (IsSuppAbsLePred hind) key
    rw [map_mul, artin_galois_eq_of_mvpoly_poly_lem_182, artin_galois_eq_of_mvpoly_poly_lem_182] at h1
    show coreArithmeticDef_570 K a p 0 / coreArithmeticDef_570 K a s 0 = _
    rw [mvpoly_poly_cont_eq_lem_14] at h0 ⊢; rw [mvpoly_poly_cont_eq_lem_14]
    exact (eq_div_of_mul_eq h0 h1).symm
  · have h1 := congrArg (spec hind) key
    rw [map_mul, artin_galois_eq_of_mvpoly_poly_lem_200, artin_galois_eq_of_mvpoly_poly_lem_200] at h1
    have h2 : ((fun w => coreArithmeticDef_570 K a p w / coreArithmeticDef_570 K a s w : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) * matrixLinearDef_252 K a s = matrixLinearDef_252 K a p := by
      rw [mvpoly_poly_ne_zero_lem_276, mvpoly_poly_ne_zero_lem_276, ← Germ.coe_mul, Germ.coe_eq]
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with w hw
      simp [hw]
    exact (artin_galois_eventually_of_mvpoly_poly_lem_10 hind hs).mul_left_inj.1 (h1.trans h2.symm)

theorem schemes_curves_eq_of_scheme_lem_720 (hind : AlgebraicIndependent K a) :
    (spec hind).comp (algebraMap (MvPolynomial (Fin n) K) (MatrixLinearNs718 n K)) = matrixLinearDef_252 K a := IsLocalization.lift_comp _

variable (K a) in
def WittSubspaceNs680 (y : (Fin n → ℂ) → ℂ) : Polynomial (MvPolynomial (Fin n) K) →+* Germ (𝓝 (0 : Fin n → ℂ)) ℂ :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun w => (Polynomial.evalRingHom (y w)).comp (Polynomial.mapRingHom (mvpolyPolyDef_1230 K a w)))

theorem poly_eq_lem_350 (y : (Fin n → ℂ) → ℂ) :
    Polynomial.eval₂RingHom (matrixLinearDef_252 K a) (y : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = WittSubspaceNs680 K a y := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    show ((fun w => mvpolyPolyDef_1230 K a w c : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (mvpolyPolyDef_1230 K a w) (Polynomial.C c)) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp
  · rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    show ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) =
      ((fun w => Polynomial.eval (y w) (Polynomial.map (mvpolyPolyDef_1230 K a w) Polynomial.X) : (Fin n → ℂ) → ℂ) : Germ _ ℂ)
    rw [Germ.coe_eq]
    exact Filter.Eventually.of_forall fun w => by simp

theorem mvpoly_poly_eventually_lem_12 (val_fld_5594 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100) {κ : Type} [Fintype κ] (x : κ → ℂ) (j : Fin n → κ) (ha : ∀ i, x (j i) = a i)
    (hind : AlgebraicIndependent K a)
    (halg : ∀ k, ∃ P : Polynomial (MatrixLinearNs718 n K), P ≠ 0 ∧ P.eval₂ (IsSuppAbsLePred hind) (x k) = 0) :
    ∃ Y : (Fin n → ℂ) → κ → ℂ, (∀ k, AnalyticAt ℂ (fun w => Y w k) 0) ∧ Y 0 = x ∧
      (∀ i, ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), Y w (j i) = x (j i) + w i) ∧
      ∀ P : MvPolynomial κ K, eval₂ K.subtype x P = 0 →
        ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), eval₂ K.subtype (Y w) P = 0 := by
  classical
  letI : Algebra (MatrixLinearNs718 n K) ℂ := (IsSuppAbsLePred hind).toAlgebra
  have h_step_hyp_58674 : algebraMap (MatrixLinearNs718 n K) ℂ = IsSuppAbsLePred hind := rfl
  haveI : CharZero (MatrixLinearNs718 n K) := RingHom.charZero (IsSuppAbsLePred hind)
  have hint : ∀ k, IsIntegral (MatrixLinearNs718 n K) (x k) := fun k => by
    obtain ⟨P, hP, h⟩ := halg k
    exact IsAlgebraic.isIntegral (show IsAlgebraic (MatrixLinearNs718 n K) (x k) from ⟨P, hP, by rw [Polynomial.aeval_def]; exact h⟩)
  set E := IntermediateField.adjoin (MatrixLinearNs718 n K) (Set.range x) with hE
  haveI : FiniteDimensional (MatrixLinearNs718 n K) E :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨k, rfl⟩; exact hint k)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (MatrixLinearNs718 n K) E
  set α' : ℂ := (α : ℂ) with hα'
  have h_mem_hyp_134 : IsIntegral (MatrixLinearNs718 n K) α := IsIntegral.of_finite (MatrixLinearNs718 n K) α
  have h_step_hyp_14612 : IsIntegral (MatrixLinearNs718 n K) α' := h_mem_hyp_134.map (IntermediateField.val E)
  have hR : ∀ k, ∃ PolynomialRingsNs2058 : Polynomial (MatrixLinearNs718 n K), Polynomial.aeval α' PolynomialRingsNs2058 = x k := by
    intro k
    have hk : (⟨x k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ : E) ∈
        IntermediateField.adjoin (MatrixLinearNs718 n K) ({α} : Set E) := by rw [hα]; trivial
    rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      h_mem_hyp_134.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hk
    obtain ⟨PolynomialRingsNs2058, h_mem_hyp_4110⟩ := hk
    refine ⟨PolynomialRingsNs2058, ?_⟩
    have h2 := congrArg (fun z : E => (z : ℂ)) h_mem_hyp_4110
    simp only at h2
    rw [← h2]
    exact Polynomial.aeval_algHom_apply (IntermediateField.val E) α PolynomialRingsNs2058
  choose R hR using hR
  set m := minpoly (MatrixLinearNs718 n K) α' with hm
  have hsep : m.Separable := (minpoly.irreducible h_step_hyp_14612).separable
  have h_eq_hyp_1476 : Polynomial.aeval α' m = 0 := minpoly.aeval _ _
  have hdm : Polynomial.aeval α' (Polynomial.derivative m) ≠ 0 := hsep.aeval_derivative_ne_zero h_eq_hyp_1476
  obtain ⟨b, h_step_hyp_49306, artin_galois_exists_lem_376⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin n) K)) m
  set submodule_iff_lem_122 := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin n) K)) m with h_abs_hyp_162
  have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero h_step_hyp_49306
  have h_mem_hyp_2310 : submodule_iff_lem_122.map (algebraMap _ (MatrixLinearNs718 n K)) = Polynomial.C (algebraMap _ (MatrixLinearNs718 n K) b) * m := by
    rw [artin_galois_exists_lem_376, ← algebraMap_smul (MatrixLinearNs718 n K) b m, Polynomial.smul_eq_C_mul]
  let sh : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) ℂ :=
    eval₂Hom (MvPolynomial.C.comp K.subtype) fun i => MvPolynomial.C (a i) + MvPolynomial.X i
  have h_coeff_eq_hyp_48 : ∀ w, (MvPolynomial.eval w).comp sh = mvpolyPolyDef_1230 K a w := by
    intro w
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [sh, mvpolyPolyDef_1230]
    · simp [sh, mvpolyPolyDef_1230]
  set mt := submodule_iff_lem_122.map sh with hmt
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ w y, MatrixLinearNs2372.MatrixLinearNs1428.zmodDef_250 mt w y = (submodule_iff_lem_122.map (mvpolyPolyDef_1230 K a w)).eval y := by
    intro w y; simp only [MatrixLinearNs2372.MatrixLinearNs1428.zmodDef_250, hmt, Polynomial.map_map, h_coeff_eq_hyp_48]
  have h_step_hyp_49946 : mvpolyPolyDef_1230 K a 0 = (IsSuppAbsLePred hind).comp (algebraMap (MvPolynomial (Fin n) K) (MatrixLinearNs718 n K)) := by
    refine RingHom.ext fun p => ?_
    rw [mvpoly_poly_eq_lem_1762, mvpoly_poly_cont_eq_lem_14, RingHom.comp_apply, artin_galois_eq_of_mvpoly_poly_lem_182]
  have h_step_hyp_40788 : submodule_iff_lem_122.map (mvpolyPolyDef_1230 K a 0) = Polynomial.C (IsSuppAbsLePred hind (algebraMap _ _ b)) * m.map (IsSuppAbsLePred hind) := by
    rw [h_step_hyp_49946, ← Polynomial.map_map, h_mem_hyp_2310, Polynomial.map_mul, Polynomial.map_C]
  have h_step_hyp_15148 : IsSuppAbsLePred hind (algebraMap _ (MatrixLinearNs718 n K) b) ≠ 0 := by
    rw [artin_galois_eq_of_mvpoly_poly_lem_182]; intro h; exact polynomial_rings_eq_lem_496 (hind (by rw [h, map_zero]))
  have h_ne_zero_hyp_1808 : MatrixLinearNs2372.MatrixLinearNs1428.zmodDef_250 mt 0 α' = 0 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_40788, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← h_step_hyp_58674,
      ← Polynomial.aeval_def, h_eq_hyp_1476, mul_zero]
  have h_step_hyp_33338 : MatrixLinearNs2372.MatrixLinearNs1428.zmodDef_250 (Polynomial.derivative mt) 0 α' ≠ 0 := by
    have e : MatrixLinearNs2372.MatrixLinearNs1428.zmodDef_250 (Polynomial.derivative mt) 0 α' = (Polynomial.derivative (submodule_iff_lem_122.map (mvpolyPolyDef_1230 K a 0))).eval α' := by
      simp only [MatrixLinearNs2372.MatrixLinearNs1428.zmodDef_250, hmt, Polynomial.derivative_map, Polynomial.map_map, h_coeff_eq_hyp_48]
    rw [e, h_step_hyp_40788, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.derivative_map, Polynomial.eval_map, ← h_step_hyp_58674, ← Polynomial.aeval_def]
    exact mul_ne_zero h_step_hyp_15148 hdm
  obtain ⟨y, h_step_hyp_53366, hy0, h_eventually_hyp_136, -⟩ := val_fld_5594 (Fin n) mt 0 α' h_ne_zero_hyp_1808 h_step_hyp_33338
  set MatrixLinearNs812 := Polynomial.eval₂RingHom (spec hind) ((y : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) with hSP
  have h_step_hyp_20652 : MatrixLinearNs812 m = 0 := by
    have h1 : MatrixLinearNs812 (submodule_iff_lem_122.map (algebraMap _ (MatrixLinearNs718 n K))) = WittSubspaceNs680 K a y submodule_iff_lem_122 := by
      rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, schemes_curves_eq_of_scheme_lem_720, ← Polynomial.coe_eval₂RingHom,
        poly_eq_lem_350]
    have h2 : WittSubspaceNs680 K a y submodule_iff_lem_122 = 0 := by
      show ((fun w => (submodule_iff_lem_122.map (mvpolyPolyDef_1230 K a w)).eval (y w) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = 0
      rw [← Germ.coe_zero, Germ.coe_eq]
      filter_upwards [h_eventually_hyp_136] with w hw
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at hw; simpa using hw
    have h4 : MatrixLinearNs812 (Polynomial.C (algebraMap _ (MatrixLinearNs718 n K) b)) * MatrixLinearNs812 m = 0 := by rw [← map_mul, ← h_mem_hyp_2310, h1, h2]
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, artin_galois_eq_of_mvpoly_poly_lem_200, ← Polynomial.coe_eval₂RingHom, ← hSP] at h4
    exact (artin_galois_eventually_of_mvpoly_poly_lem_10 hind polynomial_rings_eq_lem_496).mul_right_eq_zero.1 h4
  have key : ∀ G : Polynomial (MatrixLinearNs718 n K), Polynomial.aeval α' G = 0 → MatrixLinearNs812 G = 0 := by
    intro G hG
    obtain ⟨H, rfl⟩ := minpoly.dvd (MatrixLinearNs718 n K) α' hG
    rw [map_mul, h_step_hyp_20652, zero_mul]
  choose f h_ne_zero_hyp_1272 core_arithmetic_eq_zero_lem_46 matrix_eq_lem_1888 using rep hind
  let Y : (Fin n → ℂ) → κ → ℂ := fun w k =>
    ∑ i ∈ Finset.range ((R k).natDegree + 1), f ((R k).coeff i) w * y w ^ i
  have h_mem_hyp_928 : ∀ k, AnalyticAt ℂ (fun w => Y w k) 0 := fun k => by
    have h := Finset.analyticAt_sum (Finset.range ((R k).natDegree + 1))
      (fun i _ => (h_ne_zero_hyp_1272 ((R k).coeff i)).mul (h_step_hyp_53366.pow i))
    convert h using 1
    funext w
    simp [Y, Finset.sum_apply]
  have h_mem_hyp_2608 : Y 0 = x := by
    funext k
    simp only [Y, core_arithmetic_eq_zero_lem_46, hy0]
    rw [← hR k, Polynomial.aeval_def, h_step_hyp_58674, Polynomial.eval₂_eq_sum_range]
  have h_le_hyp_4462 : ∀ k, ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = MatrixLinearNs812 (R k) := by
    intro k
    rw [hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    have e : (fun w => Y w k) = ∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i) := by
      funext w; simp [Y, Finset.sum_apply]
    calc ((fun w => Y w k : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (∑ i ∈ Finset.range ((R k).natDegree + 1), (f ((R k).coeff i) * y ^ i)) := by
          rw [e]; rfl
      _ = ∑ i ∈ Finset.range ((R k).natDegree + 1), Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (f ((R k).coeff i)) *
            Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) y ^ i := by simp only [map_sum, map_mul, map_pow]
      _ = _ := by simp only [matrix_eq_lem_1888]; rfl
  have h_eq_hyp_9734 : ∀ P : MvPolynomial κ K, (fun w => eval₂ K.subtype (Y w) P) =
      eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) (fun k w => Y w k) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => funext w; simp
    | add p q hp hq => rw [eval₂_add, ← hp, ← hq]; funext w; simp [eval₂_add]
    | mul_X p k hp => rw [eval₂_mul, eval₂_X, ← hp]; funext w; simp [eval₂_mul]
  set φ : K →+* Polynomial (MatrixLinearNs718 n K) :=
    (Polynomial.C).comp ((algebraMap (MvPolynomial (Fin n) K) (MatrixLinearNs718 n K)).comp MvPolynomial.C) with hφ
  have hrel : ∀ P : MvPolynomial κ K, ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) :
      Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = MatrixLinearNs812 (eval₂ φ R P) := by
    intro P
    have e1 : (Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))).comp ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype) =
        MatrixLinearNs812.comp φ := by
      ext1 c
      show ((fun _ => (c : ℂ) : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = MatrixLinearNs812 (φ c)
      rw [hφ, hSP]
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, artin_galois_eq_of_mvpoly_poly_lem_200, mvpoly_poly_ne_zero_lem_276]
      congr 1
      funext w
      simp [coreArithmeticDef_570]
    have e2 : (⇑(Germ.coeRingHom (𝓝 (0 : Fin n → ℂ))) ∘ fun k w => Y w k) = ⇑MatrixLinearNs812 ∘ R := funext h_le_hyp_4462
    calc ((fun w => eval₂ K.subtype (Y w) P : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ)
        = Germ.coeRingHom (𝓝 (0 : Fin n → ℂ)) (eval₂ ((Pi.constRingHom (Fin n → ℂ) ℂ).comp K.subtype)
            (fun k w => Y w k) P) := by rw [← h_eq_hyp_9734]; rfl
      _ = _ := by rw [MvPolynomial.eval₂_comp_left, e1, e2, ← MvPolynomial.eval₂_comp_left]
  refine ⟨Y, h_mem_hyp_928, h_mem_hyp_2608, fun i => ?_, fun P hP => ?_⟩
  · have hG : Polynomial.aeval α' (R (j i) - Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (MatrixLinearNs718 n K) (MvPolynomial.X i))) = 0 := by
      rw [map_sub, hR, Polynomial.aeval_C, h_step_hyp_58674, artin_galois_eq_of_mvpoly_poly_lem_182, aeval_X, ha, sub_self]
    have h1 := key _ hG
    rw [map_sub, sub_eq_zero, ← h_le_hyp_4462, hSP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, artin_galois_eq_of_mvpoly_poly_lem_200, mvpoly_poly_ne_zero_lem_276,
      Germ.coe_eq] at h1
    filter_upwards [h1] with w hw
    rw [hw]; simp [coreArithmeticDef_570, ha]
  · have hG : Polynomial.aeval α' (eval₂ φ R P) = 0 := by
      have e := MvPolynomial.eval₂_comp_left (Polynomial.aeval α').toRingHom φ R P
      have e1 : (Polynomial.aeval α').toRingHom.comp φ = K.subtype := by
        ext1 c
        show Polynomial.aeval α' (φ c) = (c : ℂ)
        rw [hφ, RingHom.comp_apply, RingHom.comp_apply, Polynomial.aeval_C, h_step_hyp_58674, artin_galois_eq_of_mvpoly_poly_lem_182, MvPolynomial.aeval_C]
        rfl
      have e2 : (⇑(Polynomial.aeval α').toRingHom ∘ R) = x := funext hR
      rw [e1, e2] at e
      exact e.trans hP
    have h1 := key _ hG
    rw [← hrel, ← Germ.coe_zero, Germ.coe_eq] at h1
    exact h1

end OptimalSubvarieties.BinaryPolynomial.ProjectiveVarieties
