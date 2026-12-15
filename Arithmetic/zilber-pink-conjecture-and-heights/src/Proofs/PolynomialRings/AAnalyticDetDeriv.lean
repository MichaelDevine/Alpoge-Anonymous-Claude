import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.CoreArithmetic.WittSubspaceNs1056AbelianHeights260
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt
import Proofs.MatrixLinear.MatrixLinearNs1428SumEqMatrix
import Proofs.TensorLiouville.OptimalSubvarietiesPolynomialRingsMem

set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 artinGaloisDef_1040)
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_106 sym mvpolyPolySuppDef_10 IsAnalyticMatrixMatrixEqPred convexMeasureDef_96)
open OptimalSubvarieties.MatrixLinearNs1428 (MatrixLinearNs1970)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 ComplexAnalyticNs74)

structure IsAnalyticDetDerivLePred : Prop where
  (mvpolyPolyDef_950 : MatrixLinearNs2372.MatrixLinearNs1428.ConvexMeasureNs1344) (complex_analytic_mem_lem_50 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred162) (prop_fld_68 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs2978) (core_arithmetic_eq_lem_15176 : OptimalSubvarieties.MatrixLinearNs1428.ArtinGaloisNs3144) (val_fld_3720 : OptimalSubvarieties.MatrixLinearNs1428.IsAnalyticNormAbsExistsPred2) (matrix_linear_mem_lem_394 : CombinatoricsGraphNs1064.IsDetEventuallyPred)

section
variable {a b : Type} [Fintype a] [Fintype b]
def contDef_18 (φ : a → b) : (b → ℂ) →L[ℂ] a → ℂ := ContinuousLinearMap.pi fun i => .proj (φ i)
theorem polynomial_rings_eq_lem_1000 (φ : a → b) (v : b → ℂ) : AnalyticAt ℂ (fun y : b → ℂ => y ∘ φ) v := (contDef_18 φ).analyticAt v
theorem matrix_mem_lem_30 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) : AnalyticAt ℂ (fun y => f (y ∘ φ)) v := AnalyticAt.comp (f := fun y : b → ℂ => y ∘ φ) h (polynomial_rings_eq_lem_1000 φ v)
theorem polynomial_rings_eq_lem_1434 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → a → ℂ} {f' : E → b → ℂ} {v : E}
    (h : AnalyticAt ℂ f v) (h' : AnalyticAt ℂ f' v) : AnalyticAt ℂ (fun y => Sum.elim (f y) (f' y)) v :=
  AnalyticAt.pi fun p => p.rec (analyticAt_pi_iff.1 h) (analyticAt_pi_iff.1 h')
theorem deriv_eq_lem_422 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) (w : b → ℂ) : fderiv ℂ (fun y => f (y ∘ φ)) v w = fderiv ℂ f (v ∘ φ) (w ∘ φ) :=
  congrArg (· w) (h.differentiableAt.hasFDerivAt.comp v (contDef_18 φ).hasFDerivAt).fderiv
end

section
variable {𝕜 : Type} [RCLike 𝕜] {E p q : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : E → Matrix p p 𝕜} {A' : E → Matrix q q 𝕜}
theorem abs_lt_lem_38 (v w : E) : convexMeasureDef_96 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) v w = fromBlocks (convexMeasureDef_96 𝕜 A v w) 0 0 (convexMeasureDef_96 𝕜 A' v w) := by
  ext (i | i) (k | k) <;> simp [convexMeasureDef_96]
theorem matrix_abs_eq_lem_26 {s : Set E} (h : IsAnalyticMatrixMatrixEqPred 𝕜 A s) (h' : IsAnalyticMatrixMatrixEqPred 𝕜 A' s) : IsAnalyticMatrixMatrixEqPred 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) s := by
  rintro (i | i) (k | k)
  exacts [h i k, analyticOnNhd_const, analyticOnNhd_const, h' i k]
end
theorem complex_analytic_eq_lem_8 {p q R : Type} [DecidableEq p] [DecidableEq q] [Ring R] (A : Matrix p p R) (A' : Matrix q q R) :
    1 - fromBlocks A 0 0 A' = fromBlocks (1 - A) 0 0 (1 - A') := by
  ext (i | i) (k | k) <;> simp [one_apply]
theorem sum_mem_lem_1478 {p q R : Type} [Fintype p] [Fintype q] [Ring R] (A B : Matrix p p R) (A' B' : Matrix q q R) :
    fromBlocks A 0 0 A' * fromBlocks B 0 0 B' = fromBlocks (A * B) 0 0 (A' * B') := by simp [fromBlocks_multiply]
theorem det_eq_of_matrix_lem_238 {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {A : Matrix p p ℂ} {A' : Matrix q q ℂ} (h : (fromBlocks A 0 0 A').det ≠ 0) :
    (fromBlocks A 0 0 A')⁻¹ = fromBlocks A⁻¹ 0 0 A'⁻¹ := by
  rw [det_fromBlocks_zero₂₁, mul_ne_zero_iff] at h
  exact inv_eq_left_inv (by rw [sum_mem_lem_1478, nonsing_inv_mul _ h.1.isUnit, nonsing_inv_mul _ h.2.isUnit, fromBlocks_one])

theorem primeZmodPrimeDef (a : CoreArithmeticStruct268) (j : IsAnalyticDetDerivLePred) (g r L : ℕ) : ∃ π : OptimalSubvarieties.artin_galois_eq_lem_4852 g r L →* MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g, ∀ γ, (π γ).1 = OptimalSubvarieties.artin_galois_mem_lem_1100 γ.1.1 ∧ ∀ v ∈ MatrixLinearNs1970 g r,
    (MatrixLinearNs2372.den γ.1.1 (sym v)).det ≠ 0 ∧ MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 γ.1 v ∈ MatrixLinearNs1970 g r ∧
      OptimalSubvarieties.tau_2 (sym (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 γ.1 v)) = MatrixLinearNs2372.arithmeticAction (π γ).1 (OptimalSubvarieties.tau_2 (sym v)) := by
  have log_sum_prod_exists_lem := a.l.val_fld_346 g r
  have abelian_heights_eq_lem_2914 := a.l.val_fld_1226 g r
  have sqrtNormIntegralDef := a.G.f.val_fld_4024
  have ex : ∀ γ : OptimalSubvarieties.artin_galois_eq_lem_4852 g r L, ∃ (γ₀ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) (c : OptimalSubvarieties.MatrixLinearNs1734 r ℚ), γ₀.1 = OptimalSubvarieties.artin_galois_mem_lem_1100 γ.1.1 ∧ c.IsSymm ∧
      MatrixLinearNs2372.combinatoricsGraphDef_32 γ.1.1 = OptimalSubvarieties.combinatorics_graph_eq_lem_20 (MatrixLinearNs2372.combinatoricsGraphDef_32 γ₀.1) b c := fun γ => by
    obtain ⟨h1, γ₀, -, -, h2, -⟩ := log_sum_prod_exists_lem.2.2.1 γ.1 (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l γ.2)
    obtain ⟨α, h3, b, c, h4, h5⟩ := ((log_sum_prod_exists_lem.1 ℚ).1 _).1 h1
    refine ⟨γ₀, b, c, h2, h4, h5.trans ?_⟩
    rw [h2, show MatrixLinearNs2372.combinatoricsGraphDef_32 (OptimalSubvarieties.artin_galois_mem_lem_1100 γ.1.1) = OptimalSubvarieties.artin_galois_mem_lem_1100 (MatrixLinearNs2372.combinatoricsGraphDef_32 γ.1.1) from rfl, h5, ((log_sum_prod_exists_lem.1 ℚ).2.2 α h3 b c).1]
  choose π b c e1 e2 matrix_linear_eq_lem_9940 using ex
  have sp := fun γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g => ((sqrtNormIntegralDef g).2.1 γ).1
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_),
    fun γ => ⟨e1 γ, fun v core_arithmetic_eq_lem_15176 => ?_⟩⟩
  · have := congrArg OptimalSubvarieties.artin_galois_mem_lem_1100 ((matrix_linear_eq_lem_9940 (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) (matrix_linear_eq_lem_9940 γ) (matrix_linear_eq_lem_9940 δ)).trans (((log_sum_prod_exists_lem.1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
    rw [((log_sum_prod_exists_lem.1 ℚ).2.2 _ (sp _) _ _).1, ((log_sum_prod_exists_lem.1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1] at this
    exact this.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  · have d : (MatrixLinearNs2372.den γ.1.1 (sym v)).det ≠ 0 := by
      rw [abelian_heights_eq_lem_2914.2.2.1 _ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l γ.2), ← e1]
      exact (((sqrtNormIntegralDef g).2.1 _).2 _ core_arithmetic_eq_lem_15176.2).1
    obtain ⟨a0, a1, -⟩ := abelian_heights_eq_lem_2914.1 _ core_arithmetic_eq_lem_15176
    have a2 := (abelian_heights_eq_lem_2914.2.1 (OptimalSubvarieties.tau_2 _) core_arithmetic_eq_lem_15176.2 (OptimalSubvarieties.polynomial_rings_eq_lem_2610 (sym v)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← matrix_linear_eq_lem_9940] at a2
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := abelian_heights_eq_lem_2914.2.1 _ (((sqrtNormIntegralDef g).2.2.2 _ (sp (π γ))).2 (OptimalSubvarieties.tau_2 _) core_arithmetic_eq_lem_15176.2).1
      (MatrixLinearNs2372.toR (MatrixLinearNs2372.combinatoricsGraphDef_32 (π γ).1) * OptimalSubvarieties.polynomial_rings_eq_lem_2610 (sym v) + OptimalSubvarieties.submoduleMatrixMatrixDef_2 (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        (((a.l.val_fld_388 g r).1 ℝ 0 0 0 0 0 (OptimalSubvarieties.submoduleMatrixMatrixDef_2 (b γ)) (MatrixLinearNs2372.toR (MatrixLinearNs2372.combinatoricsGraphDef_32 (π γ).1) * OptimalSubvarieties.polynomial_rings_eq_lem_2610 (sym v)) 0 0).2.2.2.1.smul
          (2 : ℝ)⁻¹)).map ofReal))
    refine ⟨d, ?_⟩
    rw [MatrixLinearNs1970, Set.mem_setOf, ((j.complex_analytic_mem_lem_50 _ _).2 _ d).2.1, (sqrtNormIntegralDef _).1, a2, (sqrtNormIntegralDef g).1]
    exact ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩

open PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 in
theorem polynomial_rings_exists_lem_22 {D : PolynomialRingsNs280} (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (M : ℕ) : ∃ a ρ MatrixLinearNs1262 WittSubspaceNs282, ComplexAnalyticNs74 c M a ρ MatrixLinearNs1262 WittSubspaceNs282 ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
    AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ WittSubspaceNs282 * MatrixLinearNs1262 = 1 ∧ D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := by
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : IsPolynomialRingsEqPred490 D.n P := c.B.map C *ᵥ MvPolynomial.X
  let e : IsPolynomialRingsEqPred490 D.n P → CoreArithmeticNs1920 D.n P := fun Z => 1 + ad D.L P Z + (C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (eval v).mapMatrix (e Z) = D.e2 fun i => eval v (Z i) := fun v Z => by
    have a : (eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, PolynomialRingsNs280.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (eval v) _ (Q p q)).trans
      (congrArg (· * eval v (Q p q)) (eval_C _)))
  have IsConvexMeasureExistsPred82 : ∀ v i, eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v => (he v Z).trans (congrArg _ (_root_.funext (IsConvexMeasureExistsPred82 v)))
  have e2 : ∀ v, (eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (_root_.funext fun i => (map_neg _ _).trans (congrArg _ (IsConvexMeasureExistsPred82 v i))))
  refine ⟨fun γ v => c.cd (arithmeticAction γ.1 (c.pt v)), (Units.coeHom _).comp (D.core_arithmetic_eq_of_matrix_lem_476 M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, matrix_linear_eq_zero_lem_112 D.mem⟩
  · exact (congrArg c.cd (congrFun MatrixLinearNs642.WittSubspaceNs304.core_arithmetic_eq_lem_248 _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.artin_galois_prop_lem_1672 _ (combinatorics_graph_le_lem_676 γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (MatrixLinearNs642.WittSubspaceNs304.core_arithmetic_eq_lem_24950 _ _) _)
  · have : (eval v).mapMatrix (e (-Z) * e Z) = (eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact core_arithmetic_eq_zero_lem_140 D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact core_arithmetic_eq_lem_19226 D.mem _)
    exact congrFun (congrFun this p) q

theorem polynomial_rings_eq_lem_1010 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (j : IsAnalyticDetDerivLePred) : IsWittSubspaceExistsPred90 := fun g r L M B ε => by
  obtain ⟨c, h⟩ := x.norm_exists_lem_134 B.D
  obtain ⟨a₂, ρ₂, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := h M
  obtain ⟨π, hπ⟩ := primeZmodPrimeDef a j g r L
  let S : Matrix (Fin (g + r)) (Fin (g + r)) (MvPolynomial (complexAnalyticDef_106 (g + r) ⊕ Fin c.N) ℂ) :=
    of fun i k => MvPolynomial.X (.inl (MatrixLinearNs2372.MatrixLinearNs1428.IsArtinGaloisLtPred2 i k))
  have e : ∀ v (T : CoreArithmeticNs1920 B.D.n (MvPolynomial _ ℂ)), (T.map (rename Sum.inr)).map (eval (σ := complexAnalyticDef_106 (g + r) ⊕ Fin c.N) v) = T.map (eval (v ∘ .inr)) :=
    fun v T => Matrix.ext fun _ _ => eval_rename _ _ _
  have coreArithmeticDef_1410 : ∀ v, S.map (eval v) = sym (v ∘ .inl) := fun v => Matrix.ext fun i k => (eval_X _).trans (MatrixLinearNs2372.MatrixLinearNs1428.matrix_linear_lt_lem_346 (v ∘ .inl) i k).symm
  refine ⟨⟨c, ε, fun γ v => Sum.elim (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 γ.1.1 (v ∘ .inl)) (a₂ γ.2 (v ∘ .inr)),
    ⟨⟨fun γ => fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1, by simp⟩, fun γ δ => by simp [fromBlocks_multiply, smul_smul, mul_comm, -zsmul_eq_mul]⟩,
    fromBlocks (fromBlocks 1 S 0 1) 0 0 (MatrixLinearNs1262.map (rename .inr)), fromBlocks (fromBlocks 1 (-S) 0 1) 0 0 (WittSubspaceNs282.map (rename .inr)),
    ((a.IsMatrixLinearLePred76 g r).1.preimage (contDef_18 Sum.inl).continuous).inter (c.op.1.preimage (contDef_18 Sum.inr).continuous), fun v core_arithmetic_eq_lem_15176 => ⟨?_, fun γ => ?_⟩,
    ⟨?_, by simp [fromBlocks_multiply, h₂.2]⟩, fun γ v => ⟨by rw [(polynomial_rings_eq_lem_4404.1 _ _).1], rfl⟩, fun v => ?_⟩, rfl⟩
  · rw [Prod.snd_one, (h₁ _ core_arithmetic_eq_lem_15176.2).1]
    exact (congrArg (Sum.elim · _) (j.complex_analytic_mem_lem_50 _ _).1).trans (Sum.elim_comp_inl_inr v)
  · obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := (hπ γ.1).2 _ core_arithmetic_eq_lem_15176.1
    obtain ⟨polynomial_rings_eq_lem_3516, -, -, polynomial_rings_exists_lem_690⟩ := (j.complex_analytic_mem_lem_50 _ _).2 _ mvpoly_poly_eq_lem_1986
    obtain ⟨core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352⟩ := (h₁ _ core_arithmetic_eq_lem_15176.2).2 γ.2
    exact ⟨⟨polynomial_rings_eq_lem_4406, core_arithmetic_le_lem_4402⟩, polynomial_rings_eq_lem_1434 (matrix_mem_lem_30 _ polynomial_rings_eq_lem_3516) (matrix_mem_lem_30 _ val_fld_2500), fun δ => congrArg₂ Sum.elim (polynomial_rings_exists_lem_690 _).2 (val_fld_2352 _)⟩
  · have := congrArg (rename (R := ℂ) (Sum.inr : _ → complexAnalyticDef_106 (g + r) ⊕ Fin c.N)).mapMatrix h₂.1
    rw [map_mul, map_one, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply] at this
    simp [fromBlocks_multiply, this]
  · simp only [fromBlocks_map, e, (polynomial_rings_eq_lem_4404.2 _).1, (polynomial_rings_eq_lem_4404.2 _).2, Matrix.map_neg _ (map_neg (eval v)), coreArithmeticDef_1410,
      Matrix.map_one _ (map_zero (eval v)) (map_one _), Matrix.map_zero _ (map_zero (eval v)), and_self]

variable {g r L M : ℕ} {B : CoreArithmeticNs3622 g} (G : PolynomialRingsNs1390 B r L M)
theorem matrix_linear_eq_lem_6006 (γ : ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint G.polynomial_rings_eq_lem_2166) {v : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166} (h : v ∈ G.polynomial_rings_eq_lem_2166.X) :
    ComplexAnalyticNs6.complexAnalyticDef_36 γ v = Sum.elim (MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_36 γ.1.1 (v ∘ .inl)) (G.c.cd (arithmeticAction γ.2.1 (G.c.pt (v ∘ .inr)))) :=
  (ComplexAnalyticNs6.complex_analytic_eq_lem_334 γ h).trans (G.ha γ v).1
theorem polynomial_rings_eq_lem_5412 (R : Type) [CommRing R] (γ : ComplexAnalyticNs6.IsMultiplicativeSpectrumPoint G.polynomial_rings_eq_lem_2166) :
    ComplexAnalyticNs6.complexAnalyticDef_30 R γ = fromBlocks (((G.ε γ.1 : ℤ) : R) • MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30 R γ.1.1) 0 0 (γ.2.1.1.map (Int.cast : ℤ → R)) := by
  rw [ComplexAnalyticNs6.complexAnalyticDef_30, show G.polynomial_rings_eq_lem_2166.ρ γ = _ from (G.ha γ 0).2]
  ext (i | i) (k | k) <;> simp [MatrixLinearNs2372.MatrixLinearNs1428.complexAnalyticDef_30, -zsmul_eq_mul]
end MixedShimura.A
