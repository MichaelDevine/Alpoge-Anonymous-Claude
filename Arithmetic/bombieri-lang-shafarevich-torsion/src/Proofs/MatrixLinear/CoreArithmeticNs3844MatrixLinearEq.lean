import Proofs.MatrixLinear.CoreArithmeticNs3844MatrixLinear28
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs3844
open Matrix Complex Filter Topology Metric MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct mvpolyPolyMatrixDef_12 convexMeasureDef_96)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem matrix_linear_eq_lem_13814 : IsComplexAnalyticEqPred276 := by
  intro _ prop_fld_68 g p _ _ R
  have e : ∀ J, mvpolyPolyMatrixDef_12 (fun a b : p × p => R.Hp a.1 b.1 * R.Hp a.2 b.2) J = mvpolyPolyMatrixDef_12 R.Hp J ⊗ₖ mvpolyPolyMatrixDef_12 R.Hp J := fun J => by
    ext a b; simp [mvpolyPolyMatrixDef_12]
  refine ⟨⟨⟨⟨fun γ => R.ρ γ ⊗ₖ R.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩,
    ⟨⟨fun a => R.matrix_fld_24 a ⊗ₖ 1 + 1 ⊗ₖ R.matrix_fld_24 a, fun a b => by rw [map_add, add_kronecker, kronecker_add]; abel⟩,
      fun c a => by simp [smul_kronecker, kronecker_smul]⟩, fun a b => R.Hp a.1 b.1 * R.Hp a.2 b.2,
    fun v h => e _ ▸ (R.pos v h).kronecker (R.pos v h), fun γ v h => ?_, fun v h w => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have : (R.ρ γ ⊗ₖ R.ρ γ).map (Int.cast : ℤ → ℝ) = (R.ρ γ).map Int.cast ⊗ₖ (R.ρ γ).map Int.cast := by ext; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, this, ← kroneckerMap_transpose, ← mul_kronecker_mul, R.inv γ v h]
  · have d : ∀ i j, DifferentiableAt ℝ (fun y => mvpolyPolyMatrixDef_12 R.Hp (IsAbsExistsPred380 y) i j) v := fun i j =>
      (AnalyticAt.aeval_mvPolynomial (fun e : PolynomialRingsNs1822 g × PolynomialRingsNs1822 g => (prop_fld_68 g).2.1 e.1 e.2 v h) (R.Hp i j)).differentiableAt
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e, mul_add, ← mul_kronecker_mul, mul_one, ← R.deriv_sum_eq_of_coeff_lem v h w]
    ext a b
    simp only [convexMeasureDef_96, of_apply, kroneckerMap_apply, Matrix.add_apply, fderiv_fun_mul (d _ _) (d _ _), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring

theorem submodule_mem_lem_272 {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    {s : Set M} {p : Submodule R N} {y : M} (hy : y ∈ Submodule.span R s) (h : ∀ x ∈ s, f x ∈ p) : f y ∈ p :=
  (Submodule.span_le (p := p.comap f)).2 h hy

theorem convexMeasureDef_372 {p R : Type} [Fintype p] [CommRing R] (s : p ≃ p) (A B y : Matrix p p R) :
    (A ⊗ₖ Bᵀ.submatrix s s) *ᵥ (fun e => y e.1 (s e.2)) = fun e => (A * y * B) e.1 (s e.2) := by
  funext e
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
  rw [← s.sum_comp fun i => ∑ j, A e.1 j * y j i * B i (s e.2)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem matrix_linear_eq_lem_3216 : IsComplexAnalyticEqPred248 := by
  intro matrix_det_le_of_cont_lem ht linear_recurrence_eq_lem_844 g d e _ _ h S Γ hc hH cn Λ hΛ p hp q hq
  obtain ⟨R, r1, r2⟩ := matrix_det_le_of_cont_lem g
  obtain ⟨R', t1, t2⟩ := ht g _ R
  let s := Equiv.prodComm (PolynomialRingsNs1822 g) (PolynomialRingsNs1822 g)
  replace r1 : ∀ γ, R.ρ γ = complexAnalyticDef_70 γ := fun γ => ext_iff_mulVec.2 fun x =>
    (r1 γ (of (Function.curry x))).trans (convexMeasureDef_372 (.refl _) _ _ _).symm
  replace r2 : ∀ a, R.matrix_fld_24 a = complexAnalyticDef_68 a := fun a => ext_iff_mulVec.2 fun x => (r2 a (of (Function.curry x))).trans (by
    have u := convexMeasureDef_372 (.refl _) a 1 (of (Function.curry x))
    have v := convexMeasureDef_372 (.refl _) 1 a (of (Function.curry x))
    rw [transpose_one, mul_one] at u
    rw [one_mul] at v
    exact ((sub_mulVec _ _ _).trans (congrArg₂ _ u v)).symm)
  let Φ : ((PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) × PolynomialRingsNs1822 g × PolynomialRingsNs1822 g → ℝ) →ₗ[ℝ] PlacedSiteTensor g ℝ := ⟨⟨fun t => of fun a b => t (a, s b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine fun y hy => submodule_mem_lem_272 _ hy ?_
  rintro _ ⟨y, hy, rfl⟩
  have k := linear_recurrence_eq_lem_844 g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩ _ R'
    (.span ℤ ((fun (y : PlacedSiteTensor g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => submodule_mem_lem_272 (mulVecLin (R'.ρ γ.1)) hb (by
      rintro _ ⟨y, hy, rfl⟩
      refine Submodule.subset_span ⟨_, hΛ γ γ.2 y hy, (convexMeasureDef_372 s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [complexAnalyticDef_70, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  replace k := submodule_mem_lem_272 (p := submoduleDef_294 Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ submoduleDef_294 Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  simp only [id] at k
  generalize IsAbsExistsPred380 p.2.1 - IsAbsExistsPred380 q.2.1 = a at k ⊢
  have u := convexMeasureDef_372 s (complexAnalyticDef_68 a) 1 (submoduleDef_244 y)
  have v := convexMeasureDef_372 s 1 (-complexAnalyticDef_68 a) (submoduleDef_244 y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-complexAnalyticDef_68 a)ᵀ.submatrix s s = complexAnalyticDef_68 a by ext x z; simp [complexAnalyticDef_68, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (complexAnalyticDef_68 a * submoduleDef_244 y) (submoduleDef_244 y * complexAnalyticDef_68 a)).symm.subst (motive := (· ∈ submoduleDef_294 Λ)) k

section
variable (R : Type) [CommRing R]
theorem matrix_eq_lem_660 (γ δ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 R (γ * δ) = complexAnalyticDef_30 R γ * complexAnalyticDef_30 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem matrix_eq_lem_334 : complexAnalyticDef_30 R (1 : IsMultiplicativeSpectrumPoint g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_eq_lem_544 (γ : IsMultiplicativeSpectrumPoint g) : complexAnalyticDef_30 R γ⁻¹ * complexAnalyticDef_30 R γ = 1 := by rw [← matrix_eq_lem_660, inv_mul_cancel, matrix_eq_lem_334]
def matrixLinearDef_532 (γ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g R →ₐ[R] AbelianHeightsNs14 g R :=
  .ofLinearMap (LinearMap.mulRight R (complexAnalyticDef_30 R γ⁻¹) ∘ₗ LinearMap.mulLeft R (complexAnalyticDef_30 R γ)) (by simpa using matrix_eq_lem_544 R γ⁻¹)
    fun a b => by simp [mul_assoc, ← mul_assoc (complexAnalyticDef_30 R γ⁻¹), matrix_eq_lem_544]
theorem matrix_linear_mem_lem_972 (γ : IsMultiplicativeSpectrumPoint g) (a : AbelianHeightsNs14 g R) : matrixLinearDef_532 R γ⁻¹ (matrixLinearDef_532 R γ a) = a := by
  simp [matrixLinearDef_532, mul_assoc, ← mul_assoc (complexAnalyticDef_30 R γ⁻¹), matrix_eq_lem_544]
end
theorem matrix_linear_mem_lem_1828 (γ : IsMultiplicativeSpectrumPoint g) {U U' : Set (AbelianHeightsNs14 g ℚ)} (h : ∀ a ∈ U, matrixLinearDef_532 ℚ γ a ∈ U') {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ submoduleDef_216 U) :
    matrixLinearDef_532 ℝ γ Y ∈ submoduleDef_216 U' := submodule_mem_lem_272 (matrixLinearDef_532 ℝ γ).toLinearMap hY (by
  rintro _ ⟨a, ha, rfl⟩
  exact Submodule.subset_span ⟨_, h a ha, by ext; simp [matrixLinearDef_532, complexAnalyticDef_30, Matrix.mul_apply]⟩)

theorem matrix_linear_mem_lem_136 (γ : IsMultiplicativeSpectrumPoint g) (a b : AbelianHeightsNs14 g ℝ) : (matrixLinearDef_532 ℝ γ a * b).trace = (a * matrixLinearDef_532 ℝ γ⁻¹ b).trace := by
  change (complexAnalyticDef_30 ℝ γ * a * complexAnalyticDef_30 ℝ γ⁻¹ * b).trace = (a * (complexAnalyticDef_30 ℝ γ⁻¹ * b * complexAnalyticDef_30 ℝ γ⁻¹⁻¹)).trace
  rw [inv_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
theorem polynomial_rings_mem_lem_2 {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {U : Set (AbelianHeightsNs14 g ℚ)} (h : ∀ a ∈ U, MatrixLinearNs1428.IsMatrixSumExistsPred6 ℝ Γ a) {Y : AbelianHeightsNs14 g ℝ} (hY : Y ∈ submoduleDef_216 U) :
    MatrixLinearNs1428.IsSumExistsPred16 Γ Y := by
  let Ψ : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ → AbelianHeightsNs14 g ℝ := .pi fun b => LinearMap.mulRight ℝ b - LinearMap.mulLeft ℝ b
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
    (submodule_mem_lem_272 (p := .span ℝ (complexAnalyticDef_136 ℝ '' (Γ : Set (IsMultiplicativeSpectrumPoint g)))) Ψ hY (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨s, c, u, v⟩ := h a ha
      have : Ψ (a.map Rat.cast) = ∑ γ ∈ s, (c γ : ℝ) • (complexAnalyticDef_136 ℝ γ - complexAnalyticDef_136 ℝ 1) := funext fun b =>
        (v b).trans (by simp [complexAnalyticDef_136, matrix_eq_lem_334, Finset.sum_apply])
      beta_reduce
      rw [this]
      exact sum_mem fun γ x => Submodule.smul_mem _ _ (sub_mem
        (Submodule.subset_span ⟨γ, u γ x, rfl⟩) (Submodule.subset_span ⟨1, Γ.one_mem, rfl⟩))))
  exact ⟨l.support, l, l1, fun b => (congrFun sqrtNormIntegralDef b).symm.trans (by simp [Finsupp.linearCombination_apply, Finsupp.sum])⟩

theorem matrix_linear_eq_lem_12688 : IsComplexAnalyticEqPred246 := by
  intro prop_fld_68 mon val_fld_2452 core_arithmetic_le_lem_6338 g d e _ _ h S Γ hc hH cn
  obtain ⟨𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := mon g d e h S Γ hc cn g ⟨id, Γ.subtype, fun p a => ⟨analyticAt_id, hH p a⟩, fun _ _ _ => rfl⟩
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := core_arithmetic_le_lem_6338 g 𝔫 (sym p.2.1)
    ⟨hH p hp, n1, fun a ha => polynomial_rings_le_lem_1608 p.2.1 ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show artinGaloisDef_132 (sym p.2.1) = IsAbsExistsPred380 p.2.1 from rfl] at a2
  simp only [Subgroup.range_subtype] at polynomial_rings_le_lem_1756
  replace polynomial_rings_not_lem_24 : ∀ q ∈ S, ∀ q' ∈ S, IsAbsExistsPred380 q.2.1 - IsAbsExistsPred380 q'.2.1 ∈ matrixLinearDef_666 𝔫 := fun q a q' b => polynomial_rings_not_lem_24 q.2.1 ⟨q, a, rfl⟩ q'.2.1 ⟨q', b, rfl⟩
  have mv : ∀ γ, ∀ q ∈ S, IsAbsExistsPred380 (IsAbsEqPred26 γ q.2).1 = matrixLinearDef_532 ℝ γ (IsAbsExistsPred380 q.2.1) := fun γ q a => ((prop_fld_68 g).2.2 γ).2 _ (hH q a)
  have st : ∀ γ ∈ Γ, ∀ Y ∈ matrixLinearDef_666 𝔫, matrixLinearDef_532 ℝ γ Y ∈ matrixLinearDef_666 𝔫 := fun γ a Y => matrix_linear_mem_lem_1828 γ fun x hx => by
    refine convexMeasureDef_106 (𝔫.comap (matrixLinearDef_532 ℚ γ).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := matrix_linear_mem_lem_1828 γ⁻¹ (U' := {x | matrixLinearDef_532 ℚ γ x ∈ 𝔫}) (fun x hx => by
      have := matrix_linear_mem_lem_972 ℚ γ⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (polynomial_rings_not_lem_24 _ (hc.schemes_curves_eq_lem_248 γ a q b) _ (hc.schemes_curves_eq_lem_248 γ a q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, matrix_linear_mem_lem_972] at this
    exact this
  refine ⟨IsAbsExistsPred380 p.2.1 - A, fun γ a => sub_eq_zero.1 (nd (matrixLinearDef_532 ℝ γ (IsAbsExistsPred380 p.2.1 - A) - (IsAbsExistsPred380 p.2.1 - A)) ?_ fun W w => ?_),
    fun q hq => polynomial_rings_mem_lem_2 (fun a ha => ((val_fld_2452 g Γ).2 a (polynomial_rings_le_lem_1756 a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (polynomial_rings_not_lem_24 _ (hc.schemes_curves_eq_lem_248 γ a p hp) p hp) (sub_mem (st γ a A a1) a1)
  · rw [sub_mul, trace_sub, matrix_linear_mem_lem_136, (a2 W w).2, (a2 _ (st γ⁻¹ (Γ.inv_mem a) W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (polynomial_rings_not_lem_24 q hq p hp) a1

def MatrixLinearNs2220 {m n R : Type} [Zero R] (f : m → n) (A : Matrix n n R) (a : Matrix m m R) : Prop :=
  A.submatrix f f = a ∧ ∀ p r, r ∉ Set.range f → A (f p) r = 0 ∧ A r (f p) = 0
section
variable {m n k k' R : Type} [CommRing R] {f : m → n} {A B : Matrix n n R} {a b : Matrix m m R}
theorem MatrixLinearNs2220.core_arithmetic_mem_lem_6 [Fintype m] [Fintype n] (h : MatrixLinearNs2220 f A a) (hf : Function.Injective f) (Y : Matrix n k R) (t : k' → k) :
    (A * Y).submatrix f t = a * Y.submatrix f t := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_left (h.2 p r x).1 _) fun _ => h.1 ▸ rfl).symm
theorem MatrixLinearNs2220.r [Fintype m] [Fintype n] (h : MatrixLinearNs2220 f A a) (hf : Function.Injective f) (Y : Matrix k n R) (t : k' → k) :
    (Y * A).submatrix t f = Y.submatrix t f * a := by
  ext p q
  exact (Fintype.sum_of_injective f hf _ _ (fun r x => mul_eq_zero_of_right _ (h.2 q r x).2) fun _ => h.1 ▸ rfl).symm
theorem MatrixLinearNs2220.T (h : MatrixLinearNs2220 f A a) : MatrixLinearNs2220 f Aᵀ aᵀ := ⟨congrArg transpose h.1, fun p r x => (h.2 p r x).symm⟩
theorem MatrixLinearNs2220.core_arithmetic_prop_lem_12 (h : MatrixLinearNs2220 f A a) (h' : MatrixLinearNs2220 f B b) : MatrixLinearNs2220 f (A - B) (a - b) :=
  ⟨congrArg₂ (· - ·) h.1 h'.1, fun p r x => by simp [h.2 p r x, h'.2 p r x]⟩
theorem MatrixLinearNs2220.tensorKronecker (h : MatrixLinearNs2220 f A a) (h' : MatrixLinearNs2220 f B b) : MatrixLinearNs2220 (Prod.map f f) (A ⊗ₖ B) (a ⊗ₖ b) :=
  ⟨h.1 ▸ h'.1 ▸ rfl, fun p r x => by
    rw [Set.range_prodMap, Set.mem_prod, not_and_or] at x
    rcases x with x | x
    exacts [by simp [h.2 p.1 _ x], by simp [h'.2 p.2 _ x]]⟩
theorem matrix_linear_eq_lem_5058 (c : Bool → AbelianHeightsNs14 g R) (j : Bool) : MatrixLinearNs2220 (matrixLinearDef_28 j) (complexAnalyticDef_54 c) (c j) :=
  ⟨by ext; simp [matrix_linear_lt_lem_130], fun p r x => by
    obtain ⟨i, q, rfl⟩ := abs_exists_lem_146 r
    have : i ≠ j := fun e => x ⟨q, e ▸ rfl⟩
    simp [matrix_linear_lt_lem_130, this, this.symm]⟩
end

theorem matrix_linear_eq_lem_4820 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (γ : IsMultiplicativeSpectrumPoint g) {v : complexAnalyticDef_90 g} (h : v ∈ ArtinGaloisNs2080 g) : arithmeticAction γ.1 (sym v) = sym (complexAnalyticDef_36 γ v) := by
  obtain ⟨a, -, b, -⟩ := (core_arithmetic_eq_lem_9840 g).2.2.2 γ v h
  rw [← fromBlocks_toBlocks (complexAnalyticDef_30 ℂ γ), fromBlocks_mul_fromRows, fromRows_mul, mul_one] at b
  exact (congrArg (· * _) (fromRows_inj b).1).trans (mul_nonsing_inv_cancel_right _ _ a.isUnit)

theorem matrix_linear_eq_lem_4680 : IsComplexAnalyticEqPred22 := by
  intro core_arithmetic_eq_lem_9840 _ cont_sum_eq_lem_2 linear_recurrence_eq_lem_486 prod_mem_of_submodule_lem_12 g d e _ _ h S Γ ρ hc hH cn matrixLinearDef_486 linear_recurrence_eq_lem_836
  obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, b⟩ := cont_sum_eq_lem_2 g
  choose π hπ using mvpoly_poly_eq_lem_1986
  have mvpolyPolyAbsDef_78 : ∀ j, Function.Injective (matrixLinearDef_28 j : PolynomialRingsNs1822 g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (matrix_linear_iff_lem_848.1 e).2, fun _ _ e => (matrix_linear_iff_lem_848.1 e).2⟩
  have coreArithmeticDef_584 : ∀ p ∈ S, p.2.1 = complexAnalyticDef_56 fun j => complexAnalyticDef_116 j p.2.1 := fun p a => by
    obtain ⟨v, x⟩ := matrixLinearDef_486.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => polynomial_rings_eq_lem_4406 j (hH p a)
  have complexAnalyticDef_86 : ∀ p ∈ S, ∀ j, MatrixLinearNs2220 (matrixLinearDef_28 j) (IsAbsExistsPred380 p.2.1) (artinGaloisDef_132 (sym (complexAnalyticDef_116 j p.2.1))) := fun p a j =>
    ((congrArg IsAbsExistsPred380 (coreArithmeticDef_584 p a)).trans (B p a).2.1).symm ▸ matrix_linear_eq_lem_5058 (fun j => IsAbsExistsPred380 (complexAnalyticDef_116 j p.2.1)) j
  have h_step_hyp_63118 : ∀ (γ : Γ) j, MatrixLinearNs2220 (matrixLinearDef_28 j) γ.1.1 (ρ j γ).1 := fun γ j => (matrixLinearDef_486.2 γ).symm ▸ matrix_linear_eq_lem_5058 _ j
  have bi : ∀ (γ : Γ) j, MatrixLinearNs2220 (matrixLinearDef_28 j) (γ.1⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => map_inv (ρ j) γ ▸ h_step_hyp_63118 γ⁻¹ j
  have h_le_hyp_9428 : ∀ (γ : Γ) j, MatrixLinearNs2220 (matrixLinearDef_28 j) (complexAnalyticDef_30 ℝ γ.1) (complexAnalyticDef_30 ℝ (ρ j γ)) := fun γ j => by
    rw [complexAnalyticDef_30, matrixLinearDef_486.2 γ, matrix_linear_eq_lem_4352 Int.cast Int.cast_zero]; exact matrix_linear_eq_lem_5058 _ j
  have mvpoly_poly_card_le_lem_30 : ∀ (γ : Γ) j Z, (complexAnalyticDef_136 ℝ γ.1 Z).submatrix (matrixLinearDef_28 j) (matrixLinearDef_28 j) = complexAnalyticDef_136 ℝ (ρ j γ) (Z.submatrix (matrixLinearDef_28 j) (matrixLinearDef_28 j)) := fun γ j Z => by
    rw [complexAnalyticDef_136, complexAnalyticDef_136, ← map_inv, ← (h_le_hyp_9428 γ j).core_arithmetic_mem_lem_6 (mvpolyPolyAbsDef_78 j), ← (h_le_hyp_9428 γ⁻¹ j).r (mvpolyPolyAbsDef_78 j)]; rfl
  have mvpoly_poly_eq_lem_1986 : ∀ j, MatrixLinearNs2220 (matrixLinearDef_28 j) (1 : AbelianHeightsNs14 (g + g) ℝ) 1 := fun j => (matrixLinearDef_466 g ℝ).map_one ▸ matrix_linear_eq_lem_5058 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuous_pi fun j => ?_).continuousOn, fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact polynomial_rings_eq_lem_4406 j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.schemes_curves_eq_lem_248 γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (matrix_linear_eq_lem_4820 core_arithmetic_eq_lem_9840 _ (polynomial_rings_eq_lem_4406 j (hH p a))).symm⟩
    exact (congrArg (complexAnalyticDef_116 j) ((congrArg _ (coreArithmeticDef_584 p a)).trans ((B p a).2.2.1 _ _ (matrixLinearDef_486.2 γ)))).trans ((b _).1 j)
  · simp only [← hπ]
    exact (matrixLinearDef_920 g).continuous_of_finiteDimensional.comp (by fun_prop)
  · simpa [← (h_step_hyp_63118 γ j).1, Matrix.one_apply, (mvpolyPolyAbsDef_78 j).eq_iff] using linear_recurrence_eq_lem_836 γ γ.2 (matrixLinearDef_28 j p) (matrixLinearDef_28 j q)
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have core_arithmetic_le_lem_2850 := fun j => (mvpolyPolyAbsDef_78 j).prodMap (mvpolyPolyAbsDef_78 j)
    have poly_prop_of_coeff_lem_4 := fun j => ((((complexAnalyticDef_86 p hp j).core_arithmetic_prop_lem_12 (complexAnalyticDef_86 q hq j)).tensorKronecker (mvpoly_poly_eq_lem_1986 j)).core_arithmetic_prop_lem_12 ((mvpoly_poly_eq_lem_1986 j).tensorKronecker ((complexAnalyticDef_86 p hp j).core_arithmetic_prop_lem_12 (complexAnalyticDef_86 q hq j)).T))
    let Ψ : PlacedSiteTensor (g + g) ℝ →ₗ[ℝ] PlacedSiteTensor g ℝ :=
      ⟨⟨fun t => t.submatrix (Prod.map (matrixLinearDef_28 j) (matrixLinearDef_28 j)) (Prod.map (matrixLinearDef_28 i) (matrixLinearDef_28 i)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine fun y hy => submodule_mem_lem_272 _ hy ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y' : PlacedSiteTensor (g + g) ℤ, y'.submatrix (Prod.map (matrixLinearDef_28 j) (matrixLinearDef_28 j)) (Prod.map (matrixLinearDef_28 i) (matrixLinearDef_28 i)) = y :=
      ⟨of fun a b => Function.extend (Prod.map (Prod.map (matrixLinearDef_28 j) (matrixLinearDef_28 j)) (Prod.map (matrixLinearDef_28 i) (matrixLinearDef_28 i))) (fun x => y x.1 x.2) (fun _ => 0) (a, b),
        Matrix.ext fun a b => ((core_arithmetic_le_lem_2850 j).prodMap (core_arithmetic_le_lem_2850 i)).extend_apply (fun x => y x.1 x.2) (fun _ => 0) (a, b)⟩
    have k := (Submodule.span_le (p := (submoduleDef_294 Λ).comap Ψ)).2 (by rintro _ ⟨y, a, rfl⟩; exact Submodule.subset_span ⟨_, a, rfl⟩)
      (linear_recurrence_eq_lem_486 _ d e h S Γ hc hH cn {y | y.submatrix (Prod.map (matrixLinearDef_28 j) (matrixLinearDef_28 j)) (Prod.map (matrixLinearDef_28 i) (matrixLinearDef_28 i)) ∈ Λ} (fun γ a y c => by
        have := hΛ ⟨γ, a⟩ _ c
        rw [← map_inv, complexAnalyticDef_70, complexAnalyticDef_70, ← ((h_step_hyp_63118 _ j).tensorKronecker (bi _ j).T).core_arithmetic_mem_lem_6 (core_arithmetic_le_lem_2850 j), ← ((h_step_hyp_63118 _ i).tensorKronecker (bi _ i).T).r (core_arithmetic_le_lem_2850 i)] at this
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((poly_prop_of_coeff_lem_4 j).core_arithmetic_mem_lem_6 (core_arithmetic_le_lem_2850 j) _ _) ((poly_prop_of_coeff_lem_4 i).r (core_arithmetic_le_lem_2850 i) _ _)).subst (motive := (· ∈ submoduleDef_294 Λ)) k
  · obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := prod_mem_of_submodule_lem_12 _ d e h S Γ hc hH cn
    refine ⟨Z.submatrix (matrixLinearDef_28 j) (matrixLinearDef_28 j), fun γ => by rw [← mvpoly_poly_card_le_lem_30, matrix_linear_mem_lem_1776 _ γ.2], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := matrix_linear_ne_zero_lem_38 p hp
    let Ψ : AbelianHeightsNs14 (g + g) ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ := ⟨⟨fun t => t.submatrix (matrixLinearDef_28 j) (matrixLinearDef_28 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := matrix_linear_eq_lem_5058 (fun _ => x) j
    have k : Ψ _ ∈ U := (v (complexAnalyticDef_54 fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _
      (((mvpoly_poly_card_le_lem_30 ⟨γ, u γ a⟩ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (complexAnalyticDef_86 p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (mvpolyPolyAbsDef_78 j) _ _) (t.core_arithmetic_mem_lem_6 (mvpolyPolyAbsDef_78 j) _ _)).subst (motive := (· ∈ U)) k

end MatrixLinearNs2372.CoreArithmeticNs3844
