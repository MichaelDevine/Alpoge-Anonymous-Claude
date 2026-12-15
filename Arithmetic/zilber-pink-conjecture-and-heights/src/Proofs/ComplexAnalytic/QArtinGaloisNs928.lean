import Proofs.ComplexAnalytic.QComplexAnalyticEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs1486MvpolyPolyTot
import Proofs.MatrixLinear.LMatrixLinearMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix Complex PureShimura.CoreArithmeticNs1734 PureShimura.L Filter Topology
open NormedSpace (exp)
variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℤ} {a b : IsPolynomialRingsEqPred490 D.n ℂ}

def ArtinGaloisNs928 (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ) :=
  LinearMap.ker (ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)))).mulVecLin ⊓
  ⨅ x ∈ D.submoduleAbsDef U y, (core_arithmetic_le_lem U).comap (D.pm x).mulVecLin
theorem complex_analytic_iff_lem_22 : a ∈ ArtinGaloisNs928 U t y ↔ ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t))) *ᵥ a = 0 ∧ ∀ x ∈ D.submoduleAbsDef U y, D.pm x *ᵥ a ∈ core_arithmetic_le_lem U := by simp [ArtinGaloisNs928]
theorem complex_analytic_iff_lem_36 : a ∈ ArtinGaloisNs928 U t y ↔ a ∈ convexMeasureDef_320 D U t y := by
  rw [complex_analytic_iff_lem_22, show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) = fun i => (t i : ℂ) from funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248], convexMeasureDef_320, combinatorics_graph_iff_lem_90, Set.mem_setOf]
theorem artin_galois_iff_lem_40 (h : x ∈ matrixLinearDef_666 U) : mvpoly_poly_eq_lem_10 x ∈ core_arithmetic_le_lem U := combinatorics_graph_iff_lem_90.le (Submodule.subset_span ⟨x, h, rfl⟩)
theorem submodule_le_lem_38 {M : Type} [AddCommGroup M] [Module ℂ M] (f : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M} (h : ∀ u ∈ matrixLinearDef_666 U, f (mvpoly_poly_eq_lem_10 u) ∈ W)
    (m : a ∈ core_arithmetic_le_lem U) : f a ∈ W := (combinatorics_graph_iff_lem_90.ge.trans (Submodule.span_le.2 (Set.image_subset_iff.2 h) : _ ≤ W.comap f)) m
theorem complex_analytic_iff_lem_52 (o : D.ArtinGaloisNs1668 U y) : ∃ π : CoreArithmeticNs1920 D.n ℝ, π * π = π ∧ (∀ v, π.map ofReal *ᵥ v = 0 ↔ v ∈ core_arithmetic_le_lem U) ∧ (∀ w, π *ᵥ w = 0 ↔ w ∈ matrixLinearDef_666 U) ∧
    ∀ u ∈ matrixLinearDef_666 U, Commute π (ad D.L ℝ u) := by
  obtain ⟨N, v, p⟩ := complex_analytic_exists_lem_92 o
  have P : H.CombinatoricsGraphNs296.MatrixLinearNs342 D (matrixLinearDef_666 U) N _ := ⟨MatrixLinearNs806.MatrixLinearNs160.submoduleAbsDef_2 p, fun a _ m => MatrixLinearNs806.MatrixLinearNs160.core_arithmetic_eq_lem_192 p a m, complex_analytic_eq_zero_lem_56 o⟩
  have MatrixLinearNs996 := (MatrixLinearNs806.MatrixLinearNs160.tensorLiouvilleDef_20 p).ne'
  generalize MatrixLinearNs2372.matrixMatrixDef_80 v = e at P
  have k : ∀ w, (1 - (N : ℝ)⁻¹ • e) *ᵥ w = 0 ↔ w ∈ matrixLinearDef_666 U := fun w => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun q => q ▸ Submodule.smul_mem _ _ (P.mem w), fun m => by rw [P.polynomial_rings_exists_lem m, inv_smul_smul₀ MatrixLinearNs996]⟩
  refine ⟨_, by rw [mul_sub, mul_one, mul_smul_comm, (ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, (k _).2 (P.mem w), zero_mulVec] : _ * e = 0), smul_zero, sub_zero], fun v => ⟨fun q => ?_,
      submodule_le_lem_38 (mulVecLin _) (W := ⊥) fun u m => (matrix_linear_eq_of_matrix_lem_1158 _ u).symm.trans (by rw [(k u).2 m]; rfl)⟩, k, fun u m =>
    (Commute.one_left _).sub_left ((P.sum_iff_lem (matrix_linear_iff_lem_510 o.2.1 u m)).smul_left _)⟩
  rw [ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_iff_lem_1276 v, mulVec_add, mulVec_smul, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158] at q
  rw [ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_iff_lem_1276 v]
  exact add_mem (artin_galois_iff_lem_40 ((k _).1 ((ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_11126 _ _).symm.trans (by rw [q, map_zero])))) (Submodule.smul_mem _ _
    (artin_galois_iff_lem_40 ((k _).1 ((ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_576 _ _).symm.trans (by rw [q, map_zero])))))
open scoped Matrix.Norms.Operator in
theorem complex_analytic_mem_lem_42 (G : GeneralPosition D U t y) (h : a ∈ core_arithmetic_le_lem U) (k : b ∈ ArtinGaloisNs928 U t y) : ad D.L ℂ a *ᵥ b ∈ ArtinGaloisNs928 U t y := by
  refine submodule_le_lem_38 ((mulVecBilin ℂ ℂ).flip b ∘ₗ matrixDef_478 D.L ℂ) (fun u m => ?_) h
  obtain ⟨l, hl⟩ := (matrixDef_478 D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun z e => surj_iff_lem_2 fun w => by
    rw [matrix_linear_eq_lem_12614, show ad D.L ℂ z = 0 from e, mul_zero, trace_zero])
  replace hl : ∀ z, l (ad D.L ℂ z) = z := LinearMap.congr_fun hl
  obtain ⟨π, -, p, -⟩ := complex_analytic_iff_lem_52 (abelian_heights_eq_lem_404 G.1)
  refine complex_analytic_iff_lem_22.2 ⟨(matrix_linear_eq_lem_128 _ _ b).trans (by
    rw [(complex_analytic_iff_lem_22.1 (complex_analytic_iff_lem_36.2 (submodule_mem_lem_322 G (artin_galois_iff_lem_40 m)))).1, (complex_analytic_iff_lem_22.1 k).1, sum_eq_zero_lem_176]; simp), fun x n => ?_⟩
  have := H.CoreArithmeticNs1486.mvpoly_poly_tot_deg_le_lem_236 (((π.map ofReal * D.pm x).mulVecLin ∘ₗ l).restrictScalars ℝ) (ad D.L ℂ (mvpoly_poly_eq_lem_10 u)) (ad D.L ℂ b) fun s => by
    have e : s • ad D.L ℂ (mvpoly_poly_eq_lem_10 u) = (ad D.L ℝ (s • u)).map ofReal := by
      rw [← matrix_eq_lem_400, show mvpoly_poly_eq_lem_10 (s • u) = (s : ℂ) • mvpoly_poly_eq_lem_10 u from funext fun _ => ofReal_mul _ _, matrix_linear_eq_zero_lem_1314, coe_smul]
    have c : ∀ A : CoreArithmeticNs1920 D.n ℝ, exp (A.map ofReal) = (exp A).map ofReal := fun A => (NormedSpace.map_exp (ofRealHom.mapMatrix : CoreArithmeticNs1920 D.n ℝ →+* CoreArithmeticNs1920 D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) A).symm
    have i := core_arithmetic_eq_lem_19690 (ad D.L ℂ (mvpoly_poly_eq_lem_10 (s • u)))
    have i' := mul_eq_one_comm.1 i
    have g := core_arithmetic_mem_lem_320 (L := D.L) (mvpoly_poly_eq_lem_10 (s • u))
    have st := matrix_linear_iff_lem_510 G.1.2.1 _ ((matrixLinearDef_666 U).smul_mem s m)
    have q := (complex_analytic_iff_lem_22.1 k).2 _ ⟨cont_mem_lem_18 (s • u) n.1, sub_mem (matrix_linear_mem_of_submodule_lem_10 st x (sub_add_cancel x y ▸ add_mem n.2 G.1.2.2)) G.1.2.2⟩
    rw [core_arithmetic_eq_lem_25652, matrix_linear_eq_of_matrix_lem_1158, ← c, ← matrix_eq_lem_400, g.IsPolyCoeffNatDegNeZeroPred i, core_arithmetic_eq_lem_15668 i',
      ← core_arithmetic_eq_lem_25652] at q
    replace q := submodule_le_lem_38 (exp (-ad D.L ℂ (mvpoly_poly_eq_lem_10 (s • u)))).mulVecLin (fun w r => by
      rw [mulVecLin_apply, ← matrix_linear_eq_lem_11984, show -mvpoly_poly_eq_lem_10 (s • u) = mvpoly_poly_eq_lem_10 (-(s • u)) from funext fun _ => (ofReal_neg _).symm, matrix_eq_lem_400, c,
        ← matrix_linear_eq_of_matrix_lem_1158]
      exact artin_galois_iff_lem_40 (matrix_linear_mem_of_submodule_lem_10 (matrix_linear_iff_lem_510 G.1.2.1 _ (neg_mem ((matrixLinearDef_666 U).smul_mem s m))) w r)) q
    rw [mulVecLin_apply, mulVec_mulVec, ← mul_assoc, ← mul_assoc, i', one_mul, ← p, mulVec_mulVec, ← mul_assoc,
      ← mulVec_mulVec] at q
    rw [smul_neg, e, ← matrix_eq_lem_400]
    exact (congrArg (fun M => _ *ᵥ l M) ((g.core_arithmetic_eq_lem_90 i).matrix_linear_eq_lem_11628 i' b).symm).trans ((congrArg _ (hl _)).trans q)
  rw [← matrix_linear_eq_lem_4996] at this
  replace this := (congrArg ((π.map ofReal * D.pm x) *ᵥ ·) (hl _)).symm.trans this
  rwa [← mulVec_mulVec, p, matrix_eq_lem_1910, mulVec_neg, neg_mem_iff] at this
theorem complex_analytic_mem_lem_40 (G : GeneralPosition D U t y) (h : a ∈ ArtinGaloisNs928 U t y) (k : b ∈ ArtinGaloisNs928 U t y) : ad D.L ℂ a *ᵥ b ∈ ArtinGaloisNs928 U t y := by
  refine complex_analytic_iff_lem_22.2 ⟨(matrix_linear_eq_lem_128 _ _ b).trans (by rw [(complex_analytic_iff_lem_22.1 h).1, (complex_analytic_iff_lem_22.1 k).1, sum_eq_zero_lem_176]; simp), fun x n => ?_⟩
  have h1 := (complex_analytic_iff_lem_22.1 h).2 x n
  have linear_recurrence_eq_lem_486 := (complex_analytic_iff_lem_22.1 k).2 x n
  have z : ∀ a, IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ (a - D.pm x *ᵥ a) = -(IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ (a - D.pm x *ᵥ a)) := fun a => by
    have c : ∀ v, IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ v = IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ n.1) : CoreArithmeticNs158 D.L (mvpoly_poly_eq_lem_10 x))]
    simp only [core_arithmetic_eq_lem_25652, coreArithmeticDef_1290, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_add, c, smul_mulVec, add_mulVec]
    module
  have d : ∀ a b, IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ a) *ᵥ b + ad D.L ℂ a *ᵥ IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 x) *ᵥ b :=
    fun a b => by rw [core_arithmetic_eq_lem_17396, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
  have w := add_mem ((complex_analytic_iff_lem_22.1 (complex_analytic_mem_lem_42 G h1 k)).2 x n) (neg_mem ((complex_analytic_iff_lem_22.1 (complex_analytic_mem_lem_42 G linear_recurrence_eq_lem_486 (sub_mem h (complex_analytic_iff_lem_36.2 (submodule_mem_lem_322 G h1))))).2 x n))
  have norm_abs_le_lem_50 := z a
  have surjDef_24 := z b
  rw [← mulVec_neg, ← matrix_eq_lem_1910] at w
  rw [← add_sub_cancel (D.pm x *ᵥ a) a, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, ← congrArg (ad D.L ℂ (a - _) *ᵥ ·)
    (add_sub_cancel (D.pm x *ᵥ b) b), mulVec_add, mulVec_add, ← add_assoc]
  generalize a - D.pm x *ᵥ a = f, b - D.pm x *ᵥ b = f' at norm_abs_le_lem_50 surjDef_24 w ⊢
  have c := congrArg (· *ᵥ ad D.L ℂ f *ᵥ f') (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ n.1) : CoreArithmeticNs158 D.L (mvpoly_poly_eq_lem_10 x))
  simp only [← mulVec_mulVec, d, mulVec_add, norm_abs_le_lem_50, surjDef_24, matrix_linear_eq_lem_11984, neg_mulVec, mulVec_neg] at c
  rwa [show D.pm x *ᵥ ad D.L ℂ f *ᵥ f' = 0 by
    simp only [core_arithmetic_eq_lem_25652, coreArithmeticDef_1290, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_add, norm_abs_le_lem_50, surjDef_24, matrix_linear_eq_lem_11984, neg_mulVec, mulVec_neg]
    linear_combination (norm := module) (-6⁻¹ : ℂ) • c, add_zero]
theorem det_eq_of_matrix_lem_250 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (f : V →ₗ[ℝ] CoreArithmeticNs1920 n ℝ)
    (A : CoreArithmeticNs1920 n ℝ) : AnalyticOnNhd ℝ (fun v => (f v + A).det) Set.univ := fun v _ => ComplexAnalyticNs6.ComplexAnalyticNs144.ComplexAnalyticNs176.det fun i j =>
  (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 (entryLinearMap ℝ ℝ i j ∘ₗ f) v).add analyticAt_const
theorem det_iff_lem_2 {n : ℕ} {R : Type} [Field R] {π A : CoreArithmeticNs1920 n R} (i : π * π = π) (c : Commute π A) :
    (A * π + (1 - π)).det ≠ 0 ↔ ∀ z, A *ᵥ z = 0 → π *ᵥ z = 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h z e => by_contra fun n => h ⟨_, n, by
    rw [mulVec_mulVec, add_mul, mul_assoc, sub_mul, i, one_mul, sub_self, add_zero, ← c.eq, ← mulVec_mulVec, e, mulVec_zero]⟩,
    fun h ⟨z, n, e⟩ => n ?_⟩
  have k := congrArg (π *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, mul_one, i, sub_self, add_zero, ← mul_assoc, c.eq, mulVec_zero] at k
  rw [mul_assoc, i] at k
  rwa [add_mulVec, k, zero_add, sub_mulVec, one_mulVec, ← i, ← mulVec_mulVec, h _ ((mulVec_mulVec _ _ _).trans k),
    sub_zero] at e
open scoped Matrix.Norms.Operator in
theorem complex_analytic_exists_of_submodule_lem_2 {V : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ v ∈ V, ∃ k ∈ V, ad D.L ℝ y *ᵥ k = 0 ∧ t.1 = exp (ad D.L ℝ v) *ᵥ k := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := matrix_linear_eq_lem_11066 (matrixDef_478 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← matrix_linear_eq_lem_13338, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, matrix_eq_lem_1910 (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  simp only [map_zero, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, sum_eq_zero_lem_176,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine .of_forall fun v => ?_
  have k := add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))
  exact ⟨_, s y m v v.2, _, k, by
    rw [mulVec_add, mulVec_add, matrix_linear_eq_zero_lem_986, zero_add]
    exact (congrArg _ (matrix_linear_eq_lem_10982 (x := ad D.L ℝ y *ᵥ v) h ⟨_, rfl⟩)).trans (add_neg_cancel _),
    congrArg Subtype.val (hπ _ (matrix_linear_mem_of_submodule_lem_10 (s _ (s y m v v.2)) _ k))⟩
theorem absZmodZmodDef_6 (V : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)) {π : CoreArithmeticNs1920 D.n ℝ} (i : π * π = π) (c : ∀ u ∈ V, Commute π (ad D.L ℝ u)) {a : V}
    (h : ∀ z, ad D.L ℝ a *ᵥ z = 0 → π *ᵥ z = 0) : (∀ᶠ v : V in 𝓝 a, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0) ∧
      ∀ b, ∃ᶠ v : V in 𝓝 b, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0 := by
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℝ (fun v : V => (ad D.L ℝ v * π + (1 - π)).det) Set.univ :=
    det_eq_of_matrix_lem_250 (LinearMap.mulRight ℝ π ∘ₗ matrixDef_478 D.L ℝ ∘ₗ V.subtype) (1 - π)
  simp only [← fun v : V => det_iff_lem_2 i (c v v.2)] at h ⊢
  exact ⟨matrix_linear_eq_lem_6810.continuous.continuousAt.eventually_ne h, fun b => not_eventually.1 fun e =>
    h (congrFun (matrix_linear_eq_lem_6810.eq_of_eventuallyEq analyticOnNhd_const e) a)⟩
theorem IsMatrixLinearPropPred (G : GeneralPosition D U t y) : ∃ b ∈ matrixLinearDef_666 U, ad D.L ℝ y *ᵥ b = 0 ∧
    ∀ v, ad D.L ℂ (mvpoly_poly_eq_lem_10 b) *ᵥ v = 0 → v ∈ core_arithmetic_le_lem U ∧ D.artinGaloisDef_152 y *ᵥ v = 0 := by
  obtain ⟨π, i, -, p, c⟩ := complex_analytic_iff_lem_52 (abelian_heights_eq_lem_404 G.1)
  obtain ⟨⟨m, mvpoly_poly_ideal_mem_lem_34, my⟩, -, -, -, a, a1, a2⟩ := G
  have s := matrix_linear_iff_lem_510 mvpoly_poly_ideal_mem_lem_34
  have matrix_linear_eq_lem_2250 : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ m).1
  obtain ⟨u, n, v, v1, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, e⟩ := (((absZmodZmodDef_6 _ i c (a := ⟨_, submodule_iff_lem_144 a1⟩) fun z e => (p z).2 (matrix_linear_iff_lem_238.2
    (show (⊥ : MatrixLinearNs1520 D.n).comap (ad D.L ℚ a).mulVecLin ≤ U from a2) (submodule_matrix_iff_lem_6.2 (by
      rw [← matrix_eq_lem_2154, e]; exact zero_mem _)))).2 _).and_eventually (complex_analytic_exists_of_submodule_lem_2 m s my)).exists
  obtain ⟨⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, n1, polynomial_rings_not_lem_24⟩ := (((absZmodZmodDef_6 (matrixLinearDef_666 U ⊓ LinearMap.ker (ad D.L ℝ y).mulVecLin) (π := -ad D.L ℝ y ^ 2) (by
    linear_combination (norm := noncomm_ring) matrix_linear_eq_lem_2250 * ad D.L ℝ y) (fun k e => (Commute.pow_left (sub_eq_zero.1
      ((matrix_linear_eq_lem_4996 y k).symm.trans ((congrArg _ e.2).trans sum_eq_zero_lem_176))) 2).neg_left) (a := ⟨y, my, matrix_linear_eq_zero_lem_986 y⟩) fun z q => by
        rw [neg_mulVec, pow_two, ← mulVec_mulVec, q, mulVec_zero, neg_zero]).2 _).and_eventually (absZmodZmodDef_6 (matrixLinearDef_666 U ⊓ LinearMap.ker
          (ad D.L ℝ y).mulVecLin) i (fun k e => c k e.1) (a := ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩) fun w q => by
    have := matrix_linear_mem_of_submodule_lem_10 (s _ (neg_mem v1)) _ ((p _).1 (n (exp (ad D.L ℝ v) *ᵥ w) (by rw [e, ← (core_arithmetic_mem_lem_320 v).matrix_linear_le_of_matrix_lem_2, q, mulVec_zero])))
    rwa [mulVec_mulVec, matrix_linear_eq_lem_11984, mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 _), one_mulVec, ← p] at this).1).exists
  have r : ∀ z, ad D.L ℝ b *ᵥ z = 0 → mvpoly_poly_eq_lem_10 z ∈ core_arithmetic_le_lem U ⊓ LinearMap.ker (D.artinGaloisDef_152 y).mulVecLin := fun z e =>
    ⟨artin_galois_iff_lem_40 ((p z).1 (polynomial_rings_not_lem_24 z e)), (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_mem_lem_512 y z).trans (by
      rw [← neg_neg (ad D.L ℝ y), ← matrix_linear_eq_lem_2250, pow_succ', ← mul_neg, ← mulVec_mulVec, n1 z e, mulVec_zero]; rfl)⟩
  refine ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, fun v q => ?_⟩
  rw [ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_iff_lem_1276 v, mulVec_add, mulVec_smul, ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_mem_lem_512, ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_mem_lem_512] at q
  have := add_mem (r _ ((ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_11126 _ _).symm.trans (by rw [q, map_zero]))) (Submodule.smul_mem _ I
    (r _ ((ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_576 _ _).symm.trans (by rw [q, map_zero]))))
  rwa [← ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_iff_lem_1276 v] at this
theorem complex_analytic_eq_zero_lem_34 (G : GeneralPosition D U t y) (h : a ∈ core_arithmetic_le_lem U) (k : ∀ u ∈ U, ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u)) *ᵥ a = 0)
    (e : ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t))) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  have absDef_232 : ∀ (φ : ℂ →ₗ[ℚ] ℚ) u v, ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u)) *ᵥ v = 0 → ad D.L ℚ u *ᵥ (φ ∘ v) = 0 := fun φ u v e => funext fun i => by
    have := congrArg φ (congrFun e i)
    rw [matrix_eq_lem_400, matrix_eq_lem_2154] at this
    simpa [mulVec, dotProduct, submoduleMatrixMatrixDef_2, ← Rat.smul_def] using this
  exact submodule_le_lem_38 ((mulVecBilin ℂ ℂ).flip b ∘ₗ matrixDef_478 D.L ℂ) (U := U ⊓ D.cen U) (W := ⊥) (fun u m => submodule_le_lem_38 (mulVecLin _)
    (U := LinearMap.ker (ad D.L ℚ (submoduleDef_248 t)).mulVecLin) (W := ⊥) (fun w r => (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_mem_lem_512 u w).trans (by
      rw [show ad D.L ℝ u *ᵥ w = 0 from matrix_linear_mem_of_submodule_lem_100 (W := ⊥) (fun x a z c => by
        rw [G.2.2.2.1 x a.1 (fun a' q => by rw [matrix_eq_lem_1910, matrix_linear_iff_lem_1120.1 a.2 a' q, neg_zero]) z c]
        exact funext fun _ => Rat.cast_zero) u m w r]
      rfl)) (convex_measure_iff_lem_52.2 fun φ => absDef_232 φ _ b e)) (convex_measure_iff_lem_52.2 fun φ => ⟨convex_measure_iff_lem_52.1 h φ, matrix_linear_iff_lem_1120.2 fun u m => absDef_232 φ u a (k u m)⟩)
theorem linear_recurrence_eq_zero_lem_50 (o : D.ArtinGaloisNs1668 U y) (h : a ∈ core_arithmetic_le_lem U) (k : ∀ u ∈ U, mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ a = 0) : a = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => Rat.cast_eq_zero.1 (congrFun (complex_analytic_eq_zero_lem_56 o _
    (submodule_iff_lem_144 (convex_measure_iff_lem_52.1 h φ)) (complex_analytic_eq_zero_lem_58 fun u m => by
      have := congrArg φ (k u m)
      rw [dotProduct_mulVec, show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u) ᵥ* matrix_linear_mem_lem_2370 D.L ℂ = fun i => ((u ᵥ* matrix_linear_mem_lem_2370 D.L ℚ) i : ℂ) from funext fun i => by
        simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, vecMul, dotProduct]] at this
      rw [matrix_linear_eq_lem_2948, dotProduct_mulVec]
      simpa [dotProduct, ← Rat.smul_def] using this)) i)

end PureShimura.CoreArithmeticNs1968.Q
