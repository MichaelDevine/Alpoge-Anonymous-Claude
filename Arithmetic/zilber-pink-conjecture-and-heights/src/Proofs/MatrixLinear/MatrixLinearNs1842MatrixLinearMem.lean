import Proofs.MatrixLinear.CoreArithmeticNs3844MatrixLinearEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.ComplexAnalyticNs108
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4)
open MvPolynomial (eval)
open MatrixLinearNs2372.CoreArithmeticNs3844
open MatrixLinearNs2372.MatrixLinearNs1428 (ConvexMeasureNs2114)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 G d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)}

theorem matrix_linear_mem_lem_1692 (matrix_det_le_of_cont_lem : MatrixLinearNs1428.IsComplexAnalyticExistsPred48) (ht : IsComplexAnalyticExistsPred28) (linear_recurrence_eq_lem_844 : MatrixLinearNs1428.MatrixLinearNs2844) (hc : AnalyticMvpolyPolyStruct h S Γ) (cn : IsConnected S) (X : ConvexMeasureNs2114 S Γ g)
    (Λ : Set (PlacedSiteTensor g ℤ)) (hΛ : ∀ γ : Γ, ∀ y ∈ Λ, complexAnalyticDef_70 (X.π γ) * y * complexAnalyticDef_70 (X.π γ)⁻¹ ∈ Λ) : ∀ p ∈ S, ∀ q ∈ S,
      Stab (complexAnalyticDef_62 (IsAbsExistsPred380 (X.pr p.2.1) - IsAbsExistsPred380 (X.pr q.2.1)) (IsAbsExistsPred380 (X.pr p.2.1) - IsAbsExistsPred380 (X.pr q.2.1))) Λ := by
  intro p hp q hq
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
  have k := linear_recurrence_eq_lem_844 G d e h S Γ hc cn g X _ R'
    (.span ℤ ((fun (y : PlacedSiteTensor g ℤ) e => y e.1 (s e.2)) '' Λ)) (fun γ b hb => submodule_mem_lem_272 (mulVecLin (R'.ρ (X.π γ))) hb (by
      rintro _ ⟨y, hy, rfl⟩
      have hγ := hΛ γ y hy
      generalize X.π γ = δ at hγ ⊢
      refine Submodule.subset_span ⟨_, hγ, (convexMeasureDef_372 s _ _ y).symm.trans ?_⟩
      rw [mulVecLin_apply, t1, r1]
      congr 2
      ext a b
      simp [complexAnalyticDef_70, s, mul_comm])) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  generalize X.pr p.2.1 = v₁ at k ⊢
  generalize X.pr q.2.1 = v₂ at k ⊢
  replace k := submodule_mem_lem_272 (p := submoduleDef_294 Λ) Φ k (by
    rintro _ ⟨b, hb, rfl⟩
    change (Φ.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _)) b ∈ submoduleDef_294 Λ
    induction hb using Submodule.span_induction with
    | mem x a => obtain ⟨y, hy, rfl⟩ := a; exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ u v => rw [map_add]; exact add_mem u v
    | smul c a _ u => rw [map_zsmul]; exact zsmul_mem u c)
  rw [t2, r2] at k
  generalize IsAbsExistsPred380 v₁ - IsAbsExistsPred380 v₂ = a at k ⊢
  have u := convexMeasureDef_372 s (complexAnalyticDef_68 a) 1 (submoduleDef_244 y)
  have v := convexMeasureDef_372 s 1 (-complexAnalyticDef_68 a) (submoduleDef_244 y)
  rw [transpose_one, submatrix_one_equiv, mul_one] at u
  rw [show (-complexAnalyticDef_68 a)ᵀ.submatrix s s = complexAnalyticDef_68 a by ext x z; simp [complexAnalyticDef_68, s, Matrix.one_apply, eq_comm], one_mul, mul_neg] at v
  erw [add_mulVec, u, v] at k
  exact (sub_eq_add_neg (complexAnalyticDef_68 a * submoduleDef_244 y) (submoduleDef_244 y * complexAnalyticDef_68 a)).symm.subst (motive := (· ∈ submoduleDef_294 Λ)) k

theorem matrix_linear_mem_lem_490 (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (mon : MatrixLinearNs1428.IsMatrixLinearNeZeroPred52) (val_fld_2452 : MatrixLinearNs1428.IsComplexAnalyticIffPred10) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (hc : AnalyticMvpolyPolyStruct h S Γ) (cn : IsConnected S)
    (X : ConvexMeasureNs2114 S Γ g) : ∃ Z : AbelianHeightsNs14 g ℝ, (∀ γ : Γ, complexAnalyticDef_136 ℝ (X.π γ) Z = Z) ∧
      ∀ p ∈ S, MatrixLinearNs1428.IsSumExistsPred16 X.π.range (IsAbsExistsPred380 (X.pr p.2.1) - Z) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ ArtinGaloisNs2080 g := fun p a => (X.matrix_linear_eq_lem_6810 p a).2
  obtain ⟨𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := mon G d e h S Γ hc cn g X
  obtain ⟨p, hp⟩ := cn.1
  obtain ⟨-, nd, -, -, ⟨A, a1, a2⟩, -⟩ := core_arithmetic_le_lem_6338 g 𝔫 (sym (X.pr p.2.1))
    ⟨hH p hp, n1, fun a ha => polynomial_rings_le_lem_1608 _ ⟨p, hp, rfl⟩ (toR a) (Submodule.subset_span ⟨a, ha, rfl⟩)⟩
  rw [show artinGaloisDef_132 (sym (X.pr p.2.1)) = IsAbsExistsPred380 (X.pr p.2.1) from rfl] at a2
  replace polynomial_rings_not_lem_24 : ∀ q ∈ S, ∀ q' ∈ S, IsAbsExistsPred380 (X.pr q.2.1) - IsAbsExistsPred380 (X.pr q'.2.1) ∈ matrixLinearDef_666 𝔫 := fun q a q' b => polynomial_rings_not_lem_24 _ ⟨q, a, rfl⟩ _ ⟨q', b, rfl⟩
  have mv : ∀ γ : Γ, ∀ q ∈ S, IsAbsExistsPred380 (X.pr (IsAbsEqPred26 γ.1 q.2).1) = matrixLinearDef_532 ℝ (X.π γ) (IsAbsExistsPred380 (X.pr q.2.1)) := fun γ q a =>
    (congrArg IsAbsExistsPred380 (X.zmod_eq_lem_226 γ q a)).trans (((prop_fld_68 g).2.2 _).2 _ (hH q a))
  have st : ∀ γ : Γ, ∀ Y ∈ matrixLinearDef_666 𝔫, matrixLinearDef_532 ℝ (X.π γ) Y ∈ matrixLinearDef_666 𝔫 := fun γ Y => matrix_linear_mem_lem_1828 (X.π γ) fun x hx => by
    refine convexMeasureDef_106 (𝔫.comap (matrixLinearDef_532 ℚ (X.π γ)).toLieHom) ?_ hx
    rintro _ ⟨q, b, rfl⟩ _ ⟨q', c, rfl⟩
    have := matrix_linear_mem_lem_1828 (X.π γ)⁻¹ (U' := {x | matrixLinearDef_532 ℚ (X.π γ) x ∈ 𝔫}) (fun x hx => by
      have := matrix_linear_mem_lem_972 ℚ (X.π γ)⁻¹ x
      rw [inv_inv] at this
      exact this.symm.subst (motive := (· ∈ 𝔫)) hx) (polynomial_rings_not_lem_24 _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 q b) _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 q' c))
    rw [mv γ q b, mv γ q' c, ← map_sub, matrix_linear_mem_lem_972] at this
    exact this
  refine ⟨IsAbsExistsPred380 (X.pr p.2.1) - A, fun γ => sub_eq_zero.1 (nd (matrixLinearDef_532 ℝ (X.π γ) (IsAbsExistsPred380 (X.pr p.2.1) - A) - (IsAbsExistsPred380 (X.pr p.2.1) - A)) ?_ fun W w => ?_),
    fun q hq => polynomial_rings_mem_lem_2 (fun a ha => ((val_fld_2452 g _).2 a (polynomial_rings_le_lem_1756 a ha)).1) ?_⟩
  · rw [map_sub, sub_sub_sub_comm, ← mv γ p hp]
    exact sub_mem (polynomial_rings_not_lem_24 _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 p hp) p hp) (sub_mem (st γ A a1) a1)
  · rw [sub_mul, trace_sub, matrix_linear_mem_lem_136, (a2 W w).2, ← map_inv, (a2 _ (st γ⁻¹ W w)).2, sub_zero]
  · rw [← sub_add]; exact add_mem (polynomial_rings_not_lem_24 q hq p hp) a1

theorem matrix_linear_eq_lem_1300 (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (cont_sum_eq_lem_2 : IsComplexAnalyticExistsPred12) (matrix_det_le_of_cont_lem : MatrixLinearNs1428.IsComplexAnalyticExistsPred48) (ht : IsComplexAnalyticExistsPred28) (linear_recurrence_eq_lem_844 : MatrixLinearNs1428.MatrixLinearNs2844) (mon : MatrixLinearNs1428.IsMatrixLinearNeZeroPred52)
    (val_fld_2452 : MatrixLinearNs1428.IsComplexAnalyticIffPred10) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (hc : AnalyticMvpolyPolyStruct h S Γ) (cn : IsConnected S) (X : ConvexMeasureNs2114 S Γ (g + g)) (ρ : Bool → Γ →* IsMultiplicativeSpectrumPoint g)
    (matrixLinearDef_486 : (∀ p ∈ S, ∃ v, X.pr p.2.1 = complexAnalyticDef_56 v) ∧ ∀ γ : Γ, (X.π γ).1 = complexAnalyticDef_54 fun j => (ρ j γ).1)
    (linear_recurrence_eq_lem_836 : ∀ γ : Γ, TensorLiouvilleNs68 4 (X.π γ).1 1) : ConvexMeasureNs1988 ρ ((fun p j => sym (complexAnalyticDef_116 j (X.pr p.2.1))) '' S) := by
  have hH : ∀ p ∈ S, X.pr p.2.1 ∈ ArtinGaloisNs2080 (g + g) := fun p a => (X.matrix_linear_eq_lem_6810 p a).2
  obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, b⟩ := cont_sum_eq_lem_2 g
  choose π hπ using mvpoly_poly_eq_lem_1986
  have mvpolyPolyAbsDef_78 : ∀ j, Function.Injective (matrixLinearDef_28 j : PolynomialRingsNs1822 g → _) := fun j =>
    Sum.map_injective.2 ⟨fun _ _ e => (matrix_linear_iff_lem_848.1 e).2, fun _ _ e => (matrix_linear_iff_lem_848.1 e).2⟩
  have coreArithmeticDef_584 : ∀ p ∈ S, (X.pr p.2.1) = complexAnalyticDef_56 fun j => complexAnalyticDef_116 j (X.pr p.2.1) := fun p a => by
    obtain ⟨v, x⟩ := matrixLinearDef_486.1 p a; simp only [x, (b v).1]
  have B := fun p a => (b _).2 fun j => polynomial_rings_eq_lem_4406 j (hH p a)
  have complexAnalyticDef_86 : ∀ p ∈ S, ∀ j, MatrixLinearNs2220 (matrixLinearDef_28 j) (IsAbsExistsPred380 (X.pr p.2.1)) (artinGaloisDef_132 (sym (complexAnalyticDef_116 j (X.pr p.2.1)))) := fun p a j =>
    ((congrArg IsAbsExistsPred380 (coreArithmeticDef_584 p a)).trans (B p a).2.1).symm ▸ matrix_linear_eq_lem_5058 (fun j => IsAbsExistsPred380 (complexAnalyticDef_116 j (X.pr p.2.1))) j
  have h_step_hyp_63118 : ∀ (γ : Γ) j, MatrixLinearNs2220 (matrixLinearDef_28 j) (X.π γ).1 (ρ j γ).1 := fun γ j => (matrixLinearDef_486.2 γ).symm ▸ matrix_linear_eq_lem_5058 _ j
  have bi : ∀ (γ : Γ) j, MatrixLinearNs2220 (matrixLinearDef_28 j) ((X.π γ)⁻¹).1 ((ρ j γ)⁻¹).1 := fun γ j => by
    rw [← map_inv, ← map_inv]; exact h_step_hyp_63118 γ⁻¹ j
  have h_le_hyp_9428 : ∀ (γ : Γ) j, MatrixLinearNs2220 (matrixLinearDef_28 j) (complexAnalyticDef_30 ℝ (X.π γ)) (complexAnalyticDef_30 ℝ (ρ j γ)) := fun γ j => by
    rw [complexAnalyticDef_30, matrixLinearDef_486.2 γ, matrix_linear_eq_lem_4352 Int.cast Int.cast_zero]; exact matrix_linear_eq_lem_5058 _ j
  have mvpoly_poly_card_le_lem_30 : ∀ (γ : Γ) j Z, (complexAnalyticDef_136 ℝ (X.π γ) Z).submatrix (matrixLinearDef_28 j) (matrixLinearDef_28 j) = complexAnalyticDef_136 ℝ (ρ j γ) (Z.submatrix (matrixLinearDef_28 j) (matrixLinearDef_28 j)) := fun γ j Z => by
    rw [complexAnalyticDef_136, complexAnalyticDef_136, ← map_inv, ← map_inv, ← (h_le_hyp_9428 γ j).core_arithmetic_mem_lem_6 (mvpolyPolyAbsDef_78 j), ← (h_le_hyp_9428 γ⁻¹ j).r (mvpolyPolyAbsDef_78 j)]
  have mvpoly_poly_eq_lem_1986 : ∀ j, MatrixLinearNs2220 (matrixLinearDef_28 j) (1 : AbelianHeightsNs14 (g + g) ℝ) 1 := fun j => (matrixLinearDef_466 g ℝ).map_one ▸ matrix_linear_eq_lem_5058 1 j
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun j => ?_), fun j γ p q => ?_, fun i j Λ hΛ => ?_, fun j => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ j; exact polynomial_rings_eq_lem_4406 j (hH p a)
  · rintro γ _ ⟨p, a, rfl⟩
    refine ⟨_, hc.schemes_curves_eq_lem_248 γ γ.2 p a, funext fun j => Eq.trans (congrArg sym ?_) (matrix_linear_eq_lem_4820 core_arithmetic_eq_lem_9840 _ (polynomial_rings_eq_lem_4406 j (hH p a))).symm⟩
    exact (congrArg (complexAnalyticDef_116 j) ((X.zmod_eq_lem_226 γ p a).trans ((congrArg _ (coreArithmeticDef_584 p a)).trans ((B p a).2.2.1 _ _ (matrixLinearDef_486.2 γ))))).trans ((b _).1 j)
  · simp only [← hπ]
    exact ((matrixLinearDef_920 g).continuous_of_finiteDimensional.comp (π j).continuous).comp_continuousOn fun p a =>
      (ContinuousAt.comp (f := fun p : WittSubspaceNs134 G d e => p.2.1) (X.matrix_linear_eq_lem_6810 p a).1.continuousAt (by fun_prop)).continuousWithinAt
  · simpa [← (h_step_hyp_63118 γ j).1, Matrix.one_apply, (mvpolyPolyAbsDef_78 j).eq_iff] using linear_recurrence_eq_lem_836 γ (matrixLinearDef_28 j p) (matrixLinearDef_28 j q)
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
      (matrix_linear_mem_lem_1692 matrix_det_le_of_cont_lem ht linear_recurrence_eq_lem_844 hc cn X {y | y.submatrix (Prod.map (matrixLinearDef_28 j) (matrixLinearDef_28 j)) (Prod.map (matrixLinearDef_28 i) (matrixLinearDef_28 i)) ∈ Λ} (fun γ y c => by
        have := hΛ γ _ c
        rw [← map_inv, complexAnalyticDef_70, complexAnalyticDef_70, ← ((h_step_hyp_63118 _ j).tensorKronecker (bi _ j).T).core_arithmetic_mem_lem_6 (core_arithmetic_le_lem_2850 j), ← ((h_step_hyp_63118 _ i).tensorKronecker (bi _ i).T).r (core_arithmetic_le_lem_2850 i)] at this
        rw [← map_inv]
        exact this) p hp q hq _ (Submodule.subset_span ⟨y, hy, rfl⟩))
    exact (congrArg₂ (· - ·) ((poly_prop_of_coeff_lem_4 j).core_arithmetic_mem_lem_6 (core_arithmetic_le_lem_2850 j) _ _) ((poly_prop_of_coeff_lem_4 i).r (core_arithmetic_le_lem_2850 i) _ _)).subst (motive := (· ∈ submoduleDef_294 Λ)) k
  · obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_mem_lem_490 prop_fld_68 mon val_fld_2452 core_arithmetic_le_lem_6338 hc cn X
    refine ⟨Z.submatrix (matrixLinearDef_28 j) (matrixLinearDef_28 j), fun γ => by rw [← mvpoly_poly_card_le_lem_30, matrix_linear_mem_lem_1776 γ], ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := matrix_linear_ne_zero_lem_38 p hp
    let Ψ : AbelianHeightsNs14 (g + g) ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ := ⟨⟨fun t => t.submatrix (matrixLinearDef_28 j) (matrixLinearDef_28 j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have t := matrix_linear_eq_lem_5058 (fun _ => x) j
    have k : Ψ _ ∈ U := (v (complexAnalyticDef_54 fun _ => x)).symm ▸ sum_mem (S := U.comap Ψ) fun γ a => Submodule.smul_mem _ _ (by
      obtain ⟨δ, rfl⟩ := u γ a
      exact ((mvpoly_poly_card_le_lem_30 δ j _).trans (congrArg _ t.1)).symm.subst (motive := (· ∈ U)) (hU _ x hx))
    rw [← (complexAnalyticDef_86 p hp j).1]
    exact (congrArg₂ (· - ·) (t.r (mvpolyPolyAbsDef_78 j) _ _) (t.core_arithmetic_mem_lem_6 (mvpolyPolyAbsDef_78 j) _ _)).subst (motive := (· ∈ U)) k

end OptimalSubvarieties.MatrixLinearNs1842
