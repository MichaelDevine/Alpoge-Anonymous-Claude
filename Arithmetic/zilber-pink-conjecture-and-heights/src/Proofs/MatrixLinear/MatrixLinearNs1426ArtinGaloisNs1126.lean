import Proofs.MatrixLinear.WittSubspaceNs178ConvexMeasureNs736

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs1426
open PureShimura Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740.A PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332 Function WittSubspaceNs178
open W (IsPolynomialRingsNeZeroPred)
open CoreArithmeticNs3740 (matrixMatrixDef_106 CoreArithmeticStepNs2 ConvexMeasureCellNs8 ArtinGaloisStruct496 IsCardProdExistsPred12)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred CoreArithmeticNs1730)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 polynomial_rings_mem_lem_578 IsCoreArithmeticEqPred2272)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open Z.PolynomialRingsNs1000 (det_eq_lem_268 combinatorics_graph_eq_lem_684 combinatorics_graph_exists_lem_284 det_eq_lem_310 matrix_eq_lem_1016)
section
variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : IsPolynomialRingsEqPred490 D.n ℝ} {x y : IsPolynomialRingsEqPred490 H.n ℝ}
structure ArtinGaloisNs1126 (H D : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : IsPolynomialRingsEqPred490 D.n ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  submoduleDef_248 : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
namespace ArtinGaloisNs1126
variable (h : ArtinGaloisNs1126 H D φ z)
include h
theorem pm (y : IsPolynomialRingsEqPred490 H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  have a : D.artinGaloisDef_152 (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.artinGaloisDef_152 y := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, matrix_eq_lem_400, ← matrix_eq_lem_2202, ← matrix_eq_lem_2202, matrix_linear_eq_lem_7480, Matrix.add_mul, h.hom, h.submoduleDef_248, add_zero]
  matrix_eq_lem_384 _ (matrix_eq_lem_2072 (matrix_eq_lem_384 I a) (matrix_linear_eq_lem_5712 a))
theorem matrix_linear_mem_lem_2366 (y : IsPolynomialRingsEqPred490 H.n ℝ) : D.artinGaloisDef_152 (φ *ᵥ y + z) *ᵥ mvpoly_poly_eq_lem_10 z = (0 : ℂ) • mvpoly_poly_eq_lem_10 z := by
  rw [matrix_linear_mem_lem_1208, matrix_linear_eq_lem_7480, add_mulVec, matrix_eq_lem_1910 (φ *ᵥ y), mulVec_mulVec, h.submoduleDef_248, zero_mulVec, neg_zero, matrix_linear_eq_zero_lem_986, add_zero, matrix_linear_eq_lem_11858, map_zero, zero_smul]
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := linear_recurrence_eq_lem_862 (matrix_eq_lem_650 (linear_recurrence_eq_lem_226 (h.pm x) (h.pm y)) (linear_recurrence_eq_lem_226 (matrix_eq_lem_2072 matrix_linear_eq_lem_12524 (h.pm x)) (matrix_eq_lem_2072 matrix_linear_eq_lem_12524 (h.pm y))))
    (((core_arithmetic_eq_lem_4782 D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((core_arithmetic_eq_lem_4782 H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [PolynomialRingsNs280.co, PolynomialRingsNs280.co, MatrixLinearNs2500.matrix_linear_mem_lem_1548, mulVec_add, (matrix_linear_eq_lem_10932 (h.matrix_linear_mem_lem_2366 x)).1, matrix_linear_eq_zero_lem_964 (h.pm x), mulVec_smul, ← matrix_linear_eq_zero_lem_964 k]
  simp
theorem IsNormAbsExistsPred8 (k : ArtinGaloisStruct496) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (a : f ∈ D.IsNormAbsExistsPred8) : (fun y => f (φ *ᵥ y + z)) ∈ H.IsNormAbsExistsPred8 := by
  obtain ⟨a, C, c, b⟩ := a
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ mvpoly_poly_coeff_le_lem_62)).1 f).1 a
  refine ⟨⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co mvpoly_poly_coeff_le_lem_62 hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co mvpoly_poly_coeff_le_lem_62 hx))⟩,
    |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem complex_analytic_prop_lem_56 : ArtinGaloisNs1126 H (IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)) φ z := ⟨h.hom, h.submoduleDef_248, fun y hy => (CombinatoricsGraphNs1064.P.norm_mem_lem _).ge (h.mem y hy)⟩
end ArtinGaloisNs1126

theorem matrix_linear_exists_lem_1160 (cn : IsDiffAbsExistsPred) (hz : z ∈ D.X) : ∃ u ∈ D.IsNormAbsExistsPred8, ∀ y ∈ D.X, u y ≠ 0 ∧ ∀ g, CoreArithmeticNs1730 D g →
    u (g *ᵥ y) * IsCardProdExistsPred12 D g y = IsCardProdExistsPred12 (IsCoreArithmeticEqPred2272 hz) g y * u y := by
  obtain ⟨G, G', r, r', e, f⟩ := combinatorics_graph_exists_lem_284 hz
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ z := by rw [← f, i.symm.core_arithmetic_mem_lem_6]
  have j : ∀ M y, (IsCoreArithmeticEqPred2272 hz).detDef_26 M y = D.detDef_26 (i.val_lt_lem_128 M) (G' *ᵥ y) := fun M y => (i.detDef_26 (m := CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 hz) (m' := D.mem) f' M y).symm
  have o : ∀ y ∈ D.X, ∀ M, (IsCoreArithmeticEqPred2272 hz).detDef_26 M y * IsCardProdExistsPred12 D G' y = D.detDef_26 (G'.map ofReal * M) y := fun y m M => by
    rw [j, ← core_arithmetic_mem_lem_210 r' m, i.core_arithmetic_eq_lem_9248, mul_assoc, matrix_eq_lem_1016 e, mul_one]
  exact ⟨IsCardProdExistsPred12 D G', CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn (G'.map ofReal), fun y m => ⟨((cn D).1 _ (det_eq_lem_268 r'.1) _ m _ (combinatorics_graph_eq_lem_684 r' m)).1, fun g p =>
    (core_arithmetic_mem_lem_210 p m _).symm.trans (o y m _).symm⟩⟩

theorem matrix_eq_zero_lem_48 (cn : IsDiffAbsExistsPred) (hz : z ∈ D.X) : IsCardProdExistsPred12 D 1 z = 1 := by
  rw [IsCardProdExistsPred12, Matrix.map_one _ ofReal_zero ofReal_one, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn hz]
theorem complex_analytic_eq_zero_lem_66 : D.co z z = 0 := by
  rw [PolynomialRingsNs280.co, (matrix_linear_eq_lem_10932 (s := 0) (by rw [matrix_linear_mem_lem_1208, matrix_linear_eq_zero_lem_986, matrix_linear_eq_lem_11858, map_zero, zero_smul])).1]; simp

theorem ncard_supp_eq_zero_of_lin_indep_lem (cn : IsDiffAbsExistsPred) {t₀ t u v : IsPolynomialRingsEqPred490 D.n ℝ} {g : CoreArithmeticNs1920 D.n ℝ} (c₀ : ad D.L ℝ t₀ * φ = 0) (c : ad D.L ℝ t * φ = 0)
    (b : D.y₀ = φ *ᵥ y + t₀) (m : φ *ᵥ y + t ∈ D.X) (m₀ : φ *ᵥ x + t₀ ∈ D.X) (m₁ : φ *ᵥ x + t ∈ D.X)
    (w : D.co D.y₀ (φ *ᵥ y + t) = mvpoly_poly_eq_lem_10 u + I • mvpoly_poly_eq_lem_10 v) (matrix_linear_eq_lem_2250 : ad D.L ℝ u * φ = 0) (IsNormLePred22 : ad D.L ℝ v * φ = 0) (a : MatrixLinearNs34 D g)
    (f : ∀ s, ad D.L ℝ s * φ = 0 → g *ᵥ s = s) : IsCardProdExistsPred12 D g (φ *ᵥ x + t) = IsCardProdExistsPred12 D g (φ *ᵥ x + t₀) := by
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 m
  have abelianHeightsDef_260 : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * φ.map ofReal = 0 := by
    rw [w, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, Matrix.add_mul, Matrix.smul_mul, matrix_eq_lem_400, matrix_eq_lem_400, ← matrix_eq_lem_2202, ← matrix_eq_lem_2202, matrix_linear_eq_lem_2250, IsNormLePred22, Matrix.map_zero _ ofReal_zero,
      smul_zero, add_zero]
  have complexAnalyticDef_38 : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * g.map ofReal = g.map ofReal * ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) := by
    rw [(det_eq_lem_268 a).2, w, mulVec_add, mulVec_smul, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, f u matrix_linear_eq_lem_2250, f v IsNormLePred22]
  have e1 : CombinatoricsGraphNs1064.P.E D (φ *ᵥ y + t) * φ.map ofReal = φ.map ofReal := by
    rw [CombinatoricsGraphNs1064.P.E, PolynomialRingsNs280.e2, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, pow_two, Matrix.mul_assoc, abelianHeightsDef_260]; simp
  have e2 : CombinatoricsGraphNs1064.P.E D (φ *ᵥ y + t) * g.map ofReal = g.map ofReal * CombinatoricsGraphNs1064.P.E D (φ *ᵥ y + t) :=
    matrix_eq_lem_650 (matrix_eq_lem_650 matrix_linear_eq_lem_12524 complexAnalyticDef_38) (matrix_eq_lem_384 _ (matrix_linear_eq_lem_5712 complexAnalyticDef_38))
  generalize CombinatoricsGraphNs1064.P.E D (φ *ᵥ y + t) = N at n1 polynomial_rings_not_lem_24 convexMeasureDef_106 e1 e2
  have k : ∀ M y, D.detDef_26 (N * M) y = D.detDef_26 M y := fun M y => by rw [PolynomialRingsNs280.detDef_26, PolynomialRingsNs280.detDef_26, ← mul_assoc _ N, convexMeasureDef_106]
  have d : ∀ y, mvpoly_poly_eq_lem_10 (φ *ᵥ y + t) - N *ᵥ mvpoly_poly_eq_lem_10 (φ *ᵥ y + t₀) = mvpoly_poly_eq_lem_10 t - N *ᵥ mvpoly_poly_eq_lem_10 t₀ := fun y => by
    rw [MatrixLinearNs2500.matrix_linear_mem_lem_1548, MatrixLinearNs2500.matrix_linear_mem_lem_1548, mulVec_add, mulVec_mulVec, e1, add_sub_add_left_eq_sub]
  have o : ∀ {s}, ad D.L ℝ s * φ = 0 → ∀ y, ad D.L ℂ (mvpoly_poly_eq_lem_10 (φ *ᵥ y)) *ᵥ mvpoly_poly_eq_lem_10 s = 0 := fun e y => by
    rw [matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_1910, mulVec_mulVec, e, zero_mulVec, neg_zero, matrix_linear_eq_lem_11858, map_zero]
  have r : ∀ y, D.artinGaloisDef_152 (φ *ᵥ y + t) *ᵥ (mvpoly_poly_eq_lem_10 t - N *ᵥ mvpoly_poly_eq_lem_10 t₀) = D.artinGaloisDef_152 t *ᵥ (mvpoly_poly_eq_lem_10 t - N *ᵥ mvpoly_poly_eq_lem_10 t₀) := fun y => by
    have := n1.2 (mvpoly_poly_eq_lem_10 (φ *ᵥ y))
    rw [show N *ᵥ mvpoly_poly_eq_lem_10 (φ *ᵥ y) = mvpoly_poly_eq_lem_10 (φ *ᵥ y) by rw [matrix_linear_eq_of_matrix_lem_1158, mulVec_mulVec, e1]] at this
    rw [PolynomialRingsNs280.artinGaloisDef_152, MatrixLinearNs2500.matrix_linear_mem_lem_1548, ← matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_lem_7480, add_mulVec, mulVec_sub, o c, matrix_linear_eq_zero_lem_964 this.symm, o c₀, mulVec_zero, sub_zero, zero_add, PolynomialRingsNs280.artinGaloisDef_152]
  have p := polynomial_rings_not_lem_24.2
  rw [b, d] at p
  have q : D.artinGaloisDef_152 (φ *ᵥ y + t) *ᵥ (mvpoly_poly_eq_lem_10 t - N *ᵥ mvpoly_poly_eq_lem_10 t₀) = I • (mvpoly_poly_eq_lem_10 t - N *ᵥ mvpoly_poly_eq_lem_10 t₀) := by
    rw [← p, mulVec_mulVec, CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_558 m, smul_mulVec]
  have := CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_25450 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 m₀ n1 (y' := φ *ᵥ x + t) ⟨m₁, by
    rw [d, (matrix_linear_eq_lem_10932 ((r x).trans ((r y).symm.trans q))).2, ← (matrix_linear_eq_lem_10932 q).2, p]⟩ (g.map ofReal)
  rw [← e2, k, ← mul_one N, k, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn m₀, mul_one] at this
  exact this.symm

theorem matrix_linear_lt_lem_334 (hz : z ∈ D.X) {v : IsPolynomialRingsEqPred490 D.n ℝ} (e : ad D.L ℝ z *ᵥ v = 0) (n : v ≠ 0) : v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v < 0 := by
  have := (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 hz).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_zero,
    smul_zero, add_zero, dotProduct_neg, neg_pos] at this
theorem matrix_linear_lt_lem_126 {q : ℝ} (h : MatrixLinearNs2500 H D φ z q) (n : H.y₀ ≠ 0) : 0 < q := by
  have a := matrix_linear_lt_lem_334 (h.mem _ mvpoly_poly_coeff_le_lem_62) (v := φ *ᵥ H.y₀) (by rw [matrix_linear_eq_zero_lem_964 (h.matrix_eq_zero_lem_70 _), matrix_linear_eq_zero_lem_986, mulVec_zero])
    fun e => n (h.inj (e.trans (mulVec_zero φ).symm))
  rw [← vecMul_transpose φ, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, h.matrix_linear_mem_lem_2370, smul_mulVec, dotProduct_smul] at a
  exact pos_of_mul_neg_left a (matrix_linear_lt_lem_334 mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_zero_lem_986 _) n).le
end

section
variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : matrixLinearDef_768 D.n}
theorem linear_recurrence_eq_of_abs_sum_lem (f : ∀ t, ad D.L ℚ t * φ = 0 → submoduleDef_162 γ *ᵥ t = t) (t : IsPolynomialRingsEqPred490 D.n ℝ) (c : ad D.L ℝ t * submoduleMatrixMatrixDef_2 φ = 0) : artinGaloisDef_1108 ℝ γ *ᵥ t = t :=
  (submodule_iff_lem_198 (U := LinearMap.eqLocus (matrixMatrixDef_106 γ).mulVecLin LinearMap.id) (W := LinearMap.eqLocus (artinGaloisDef_1108 ℝ γ).mulVecLin LinearMap.id)).2
    (fun x (e : matrixMatrixDef_106 γ *ᵥ x = x) => show artinGaloisDef_1108 ℝ γ *ᵥ matrix_linear_prop_of_prime_lem_26 x = matrix_linear_prop_of_prime_lem_26 x by rw [← matrixLinearDef_906, matrix_eq_lem_1592, e]) (matrix_linear_iff_lem_1258.2 fun l => f _ (Matrix.ext fun i j => by
      have := congrFun (submodule_mem_lem_92 (L := D.L) l t (φ *ᵥ Pi.single j 1)) i
      rw [← matrix_eq_lem_1592, mulVec_mulVec, c, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero l)))
theorem card_eq_of_matrix_lem (s : IsPolynomialRingsNeZeroPred H) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (n : φ ≠ 0) : φ.rank = H.n := by
  have k : LinearMap.ker φ.mulVecLin = ⊥ := (s.2 _ fun x y (e : φ *ᵥ y = 0) => show φ *ᵥ _ = 0 by
    rw [← matrix_linear_eq_zero_lem_964 (a x).symm, e, mulVec_zero]).resolve_right fun t => n (mulVec_injective (funext fun v =>
      (show φ *ᵥ v = 0 from t.ge Submodule.mem_top).trans (zero_mulVec v).symm))
  have := φ.mulVecLin.finrank_range_add_finrank_ker
  rwa [k, finrank_bot, add_zero, Module.finrank_fin_fun] at this
theorem core_arithmetic_eq_zero_lem_608 (s : IsPolynomialRingsNeZeroPred H) {q : ℚ} (n : φ = 0) (k : φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q • matrix_linear_mem_lem_2370 H.L ℚ) : q = 0 := by
  have : NeZero H.n := ⟨(MatrixLinearNs1676.MatrixLinearNs2072.polynomial_rings_exists_of_coeff_lem_6 s).ne'⟩
  rw [n, Matrix.mul_zero] at k
  exact (smul_eq_zero.1 k.symm).resolve_right fun e => det_ne_zero_lem_14 (R := ℚ) H.mem (by rw [e, det_zero])
end

variable {D D' : PolynomialRingsNs280} {m : ℕ} {E : Fin m → PolynomialRingsNs280} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : IsPolynomialRingsEqPred490 D'.n ℝ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {j : Fin m} {q : ℚ}
variable (π ι α z j) in
def absMeasurableDef (y : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D'.n ℝ := submoduleMatrixMatrixDef_2 α *ᵥ (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y) + z
theorem idealDef_4 (y x) : submoduleMatrixMatrixDef_2 α *ᵥ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ x + (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y)) + z = submoduleMatrixMatrixDef_2 (α * ι j) *ᵥ x + absMeasurableDef π ι α z j y := by
  rw [mulVec_add, mulVec_mulVec x, matrix_eq_lem_2850, add_assoc, absMeasurableDef]
variable (π ι j) in
theorem polynomial_rings_le_lem_6 (y) : submoduleMatrixMatrixDef_2 α *ᵥ y + z = submoduleMatrixMatrixDef_2 (α * ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y + absMeasurableDef π ι α z j y := by rw [← idealDef_4, add_sub_cancel]
variable (c : ArtinGaloisNs78 D E π ι)
include c
theorem tensorLiouvilleDef_136 (x y) : submoduleMatrixMatrixDef_2 (π j) *ᵥ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ x + (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y)) = x := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (submoduleMatrixMatrixDef_2 (π j)), c.o', one_mulVec, one_mulVec, sub_self, add_zero]
theorem tensorLiouvilleDef_94 {i} (n : i ≠ j) (x y) : submoduleMatrixMatrixDef_2 (π i) *ᵥ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ x + (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y)) = submoduleMatrixMatrixDef_2 (π i) *ᵥ y := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (submoduleMatrixMatrixDef_2 (π i)), c.z' i j n, zero_mulVec, zero_mulVec, sub_zero, zero_add]
theorem sum_eq_lem_6 (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (j x) :
    α * ι j * ad (E j).L ℚ x = ad D'.L ℚ ((α * ι j) *ᵥ x) * (α * ι j) := by
  rw [← mulVec_mulVec, ← Matrix.mul_assoc, ← l, Matrix.mul_assoc, Matrix.mul_assoc, c.linear_recurrence_eq_lem_500, mulVec_mulVec, c.o, one_mulVec]
variable (h : ArtinGaloisNs1126 D D' (submoduleMatrixMatrixDef_2 α) z)
include h
theorem coreArithmeticDef_42 {u} (e : submoduleMatrixMatrixDef_2 (π j) *ᵥ u = 0) : ad D'.L ℝ (submoduleMatrixMatrixDef_2 α *ᵥ u) * submoduleMatrixMatrixDef_2 (α * ι j) = 0 := by
  rw [matrix_eq_lem_2850, ← Matrix.mul_assoc, h.hom, Matrix.mul_assoc, c.matrix_linear_eq_lem_1882, e, sum_eq_zero_lem_176, Matrix.mul_zero, Matrix.mul_zero]
theorem convexMeasureDef_830 (j y) : ad D'.L ℝ (absMeasurableDef π ι α z j y) * submoduleMatrixMatrixDef_2 (α * ι j) = 0 := by
  rw [absMeasurableDef, matrix_linear_eq_lem_7480, Matrix.add_mul, coreArithmeticDef_42 c h (by simpa using tensorLiouvilleDef_136 c (j := j) 0 y), matrix_eq_lem_2850, ← Matrix.mul_assoc, h.submoduleDef_248, Matrix.zero_mul, add_zero]
theorem matrix_linear_ne_zero_lem_350 (hy : y ∈ D.X) (x) (hx : x ∈ (E j).X) : submoduleMatrixMatrixDef_2 (α * ι j) *ᵥ x + absMeasurableDef π ι α z j y ∈ D'.X := by
  rw [← idealDef_4]; exact h.mem _ ((c.IsCoreArithmeticEqPred hy j).mem x hx)
variable (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : (α * ι j)ᵀ * matrix_linear_mem_lem_2370 D'.L ℚ * (α * ι j) = q • matrix_linear_mem_lem_2370 (E j).L ℚ)
include l k
theorem matrix_linear_le_lem_2042 (n : α * ι j ≠ 0) : MatrixLinearNs2500 (E j) D' (submoduleMatrixMatrixDef_2 (α * ι j)) (absMeasurableDef π ι α z j D.y₀) q :=
  linear_recurrence_prop_lem_82 (card_eq_of_matrix_lem (c.s j) (sum_eq_lem_6 c l j) n) (sum_eq_lem_6 c l j) (fun x => by rw [← matrix_eq_lem_1592, mulVec_mulVec, convexMeasureDef_830 c h, zero_mulVec]) (matrix_linear_ne_zero_lem_350 c h mvpoly_poly_coeff_le_lem_62) k
theorem complex_analytic_le_lem_20 : 0 ≤ q := by
  by_cases n : α * ι j = 0
  · exact (core_arithmetic_eq_zero_lem_608 (c.s j) n k).ge
  · exact_mod_cast (matrix_linear_lt_lem_126 (matrix_linear_le_lem_2042 c h l k n) (c.s j).1).le
theorem mvpoly_poly_eq_lem (cn : IsDiffAbsExistsPred) (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (bs : D'.y₀ = submoduleMatrixMatrixDef_2 α *ᵥ D.y₀ + z) {γ : matrixLinearDef_768 D'.n} {δ : matrixLinearDef_768 (E j).n} {a b n : ℕ} (matrixLinearDef_184 : (b : ℝ) * q = a)
    (deriv_norm_integral_le_lem_2 : D'.n ≤ n) (g : γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 3) (d : δ ∈ (E j).core_arithmetic_eq_of_matrix_lem_476 3) (e : submoduleDef_162 γ * (α * ι j) = α * ι j * submoduleDef_162 δ)
    (f : ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → submoduleDef_162 γ *ᵥ t = t) (hy : y ∈ D.X) :
    artinGaloisDef_1108 ℝ γ *ᵥ (submoduleMatrixMatrixDef_2 α *ᵥ y + z) = submoduleMatrixMatrixDef_2 α *ᵥ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ arithmeticAction δ (submoduleMatrixMatrixDef_2 (π j) *ᵥ y) + (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y)) + z ∧
      IsCardProdExistsPred12 D' (artinGaloisDef_1108 ℝ γ) (submoduleMatrixMatrixDef_2 α *ᵥ y + z) ^ (b * n.factorial) = IsCardProdExistsPred12 (E j) (artinGaloisDef_1108 ℝ δ) (submoduleMatrixMatrixDef_2 (π j) *ᵥ y) ^ (a * n.factorial) := by
  have e' := matrix_linear_eq_lem_12560 (D := E j) (D' := D') e
  refine ⟨by rw [idealDef_4, polynomial_rings_le_lem_6 π ι j]; exact complexAnalyticDef_112 ⟨e', linear_recurrence_eq_of_abs_sum_lem f _ (convexMeasureDef_830 c h j y)⟩ _, ?_⟩
  by_cases n0 : α * ι j = 0
  · rw [n0] at f
    rw [core_arithmetic_eq_zero_lem_608 (c.s j) n0 k, Rat.cast_zero, mul_zero] at matrixLinearDef_184
    rw [show artinGaloisDef_1108 ℝ γ = 1 from IsMatrixLinearLePred76 fun v => (linear_recurrence_eq_of_abs_sum_lem f v (by
      rw [show submoduleMatrixMatrixDef_2 (0 : Matrix (Fin D'.n) (Fin (E j).n) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, Matrix.mul_zero])).trans
        (one_mulVec v).symm, matrix_eq_zero_lem_48 cn (h.mem y hy), Nat.cast_eq_zero.1 matrixLinearDef_184.symm, one_pow, zero_mul, pow_zero]
  have b' : D'.y₀ = submoduleMatrixMatrixDef_2 (α * ι j) *ᵥ (E j).y₀ + absMeasurableDef π ι α z j D.y₀ := by rw [bs, polynomial_rings_le_lem_6 π ι j, c.b j]
  have hx := artinGaloisDef_8 (c.h j) hy
  have core_arithmetic_le_lem_1694 := (c.IsCoreArithmeticEqPred hy j).mem _ mvpoly_poly_coeff_le_lem_62
  obtain ⟨u, v, w⟩ := prod_mem_of_submodule_lem_12 (D.co D.y₀ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ (E j).y₀ + (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y)))
  have o := matrix_linear_eq_lem_10524 (c.h j) mvpoly_poly_coeff_le_lem_62 core_arithmetic_le_lem_1694
  rw [tensorLiouvilleDef_136 c, ← c.b j, complex_analytic_eq_zero_lem_66, w, mulVec_add, mulVec_smul, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158] at o
  rw [polynomial_rings_le_lem_6 π ι j, ncard_supp_eq_zero_of_lin_indep_lem cn (convexMeasureDef_830 c h j _) (convexMeasureDef_830 c h j y) b' (matrix_linear_ne_zero_lem_350 c h hy _ mvpoly_poly_coeff_le_lem_62) (matrix_linear_ne_zero_lem_350 c h mvpoly_poly_coeff_le_lem_62 _ hx) (matrix_linear_ne_zero_lem_350 c h hy _ hx)
    (u := submoduleMatrixMatrixDef_2 α *ᵥ u) (v := submoduleMatrixMatrixDef_2 α *ᵥ v) (by rw [bs, ← idealDef_4, h.co mvpoly_poly_coeff_le_lem_62 core_arithmetic_le_lem_1694, w, mulVec_add, mulVec_smul, matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_of_matrix_lem_1158])
    (coreArithmeticDef_42 c h (funext fun i => by simpa [mvpoly_poly_eq_lem_10] using congrArg re (congrFun o.symm i)))
    (coreArithmeticDef_42 c h (funext fun i => by simpa [mvpoly_poly_eq_lem_10] using congrArg im (congrFun o.symm i))) (det_eq_lem_310 (la g)).1 (linear_recurrence_eq_of_abs_sum_lem f)]
  exact matrix_linear_eventually_lem_106 (matrix_linear_le_lem_2042 c h l k n0) cn b' matrixLinearDef_184 g (ideal_prime_eq_zero_lem sum_eq_lem_2258 (c.s j) (card_eq_of_matrix_lem (c.s j) (sum_eq_lem_6 c l j) n0) (sum_eq_lem_6 c l j) g e fun y t => polynomial_rings_mem_lem_578 (la d) t)
    ⟨e', linear_recurrence_eq_of_abs_sum_lem f _ (convexMeasureDef_830 c h j _)⟩ deriv_norm_integral_le_lem_2 hx
omit l k in
theorem all (cn : IsDiffAbsExistsPred) {K : Subgroup (matrixLinearDef_768 D'.n)} (mvpoly_poly_tot_deg_exists_lem_18 : ∀ β ∈ K, CoreArithmeticNs1730 D' (artinGaloisDef_1108 ℝ β)) {b : ℕ} {a : Fin m → ℕ} {γ : Fin m → matrixLinearDef_768 D'.n}
    {δ : ∀ j, matrixLinearDef_768 (E j).n} (g : ∀ j, γ j ∈ K) (d : ∀ j, δ j ∈ (E j).core_arithmetic_eq_of_matrix_lem_476 3) (o : ∀ j, ∀ y ∈ D.X, artinGaloisDef_1108 ℝ (γ j) *ᵥ (submoduleMatrixMatrixDef_2 α *ᵥ y + z) =
      submoduleMatrixMatrixDef_2 α *ᵥ (submoduleMatrixMatrixDef_2 (ι j) *ᵥ arithmeticAction (δ j) (submoduleMatrixMatrixDef_2 (π j) *ᵥ y) + (y - submoduleMatrixMatrixDef_2 (ι j) *ᵥ submoduleMatrixMatrixDef_2 (π j) *ᵥ y)) + z ∧
      IsCardProdExistsPred12 D' (artinGaloisDef_1108 ℝ (γ j)) (submoduleMatrixMatrixDef_2 α *ᵥ y + z) ^ b = IsCardProdExistsPred12 (E j) (artinGaloisDef_1108 ℝ (δ j)) (submoduleMatrixMatrixDef_2 (π j) *ᵥ y) ^ a j) (hy : y ∈ D.X) (s : Finset (Fin m)) :
    ∃ β ∈ K, ∃ x ∈ D.X, (∀ j, submoduleMatrixMatrixDef_2 (π j) *ᵥ x = if j ∈ s then arithmeticAction (δ j) (submoduleMatrixMatrixDef_2 (π j) *ᵥ y) else submoduleMatrixMatrixDef_2 (π j) *ᵥ y) ∧
      artinGaloisDef_1108 ℝ β *ᵥ (submoduleMatrixMatrixDef_2 α *ᵥ y + z) = submoduleMatrixMatrixDef_2 α *ᵥ x + z ∧
      IsCardProdExistsPred12 D' (artinGaloisDef_1108 ℝ β) (submoduleMatrixMatrixDef_2 α *ᵥ y + z) ^ b = ∏ j ∈ s, IsCardProdExistsPred12 (E j) (artinGaloisDef_1108 ℝ (δ j)) (submoduleMatrixMatrixDef_2 (π j) *ᵥ y) ^ a j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, y, hy, by simp, by rw [matrix_eq_lem_1670, one_mulVec], by rw [matrix_eq_lem_1670, matrix_eq_zero_lem_48 cn (h.mem y hy), one_pow]; rfl⟩
  | insert j s n ih =>
    obtain ⟨β, mvpoly_poly_eq_lem_1986, x, hx, p, r, t⟩ := ih
    have pj := (p j).trans (if_neg n)
    refine ⟨γ j * β, mul_mem (g j) mvpoly_poly_eq_lem_1986, _, (c.IsCoreArithmeticEqPred hx j).mem _ (polynomial_rings_mem_lem_578 (la (d j)) (artinGaloisDef_8 (c.h j) hx)), fun i => ?_,
      by rw [matrix_eq_lem_940, ← mulVec_mulVec, r, (o j x hx).1], ?_⟩
    · by_cases e : i = j
      · subst e; rw [tensorLiouvilleDef_136 c, pj, if_pos (Finset.mem_insert_self _ _)]
      · rw [tensorLiouvilleDef_94 c e, p i]; simp [e]
    · rw [Finset.prod_insert n, ← t, ← pj, ← (o j x hx).2, ← r, ← mul_pow, IsCardProdExistsPred12, matrix_eq_lem_940, matrix_eq_lem_2202, core_arithmetic_mem_lem_210 (mvpoly_poly_tot_deg_exists_lem_18 β mvpoly_poly_eq_lem_1986) (h.mem y hy)]
      rfl
omit k in
theorem matrix_linear_prop_of_matrix_lem (cn : IsDiffAbsExistsPred) (tensorKronecker : ArtinGaloisStruct496) (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) {M b n T W : ℕ} (LinearRecurrenceNs110 : 3 ∣ M) {q : Fin m → ℚ} {a : Fin m → ℕ}
    (matrix_linear_eq_lem_6312 : ∀ j, (α * ι j)ᵀ * matrix_linear_mem_lem_2370 D'.L ℚ * (α * ι j) = q j • matrix_linear_mem_lem_2370 (E j).L ℚ) (matrixLinearDef_184 : ∀ j, (b : ℝ) * q j = a j) (deriv_norm_integral_le_lem_2 : D'.n ≤ n)
    (sum_mem_lem_1264 : ∀ j, a j * n.factorial ≤ T) {Γ : Subgroup (matrixLinearDef_768 D.n)} (t : ∀ β ∈ Γ, IsMatrixLinearEqPred634 D.L D.y₀ β ∧ ∀ j, ∃ δ ∈ (E j).core_arithmetic_eq_of_matrix_lem_476 3,
      matrixMatrixDef_106 δ * π j = π j * matrixMatrixDef_106 β ∧ ∃ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M, submoduleDef_162 γ * (α * ι j) = α * ι j * submoduleDef_162 δ ∧ ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → submoduleDef_162 γ *ᵥ t = t)
    {Ξ : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (s : Ξ ⊆ D.X) (polynomial_rings_iff_lem_218 : ∀ j, ∃ g ∈ PolynomialRingsNs514 (E j) ((E j).core_arithmetic_eq_of_matrix_lem_476 3) W, ∀ y ∈ Ξ, g (submoduleMatrixMatrixDef_2 (π j) *ᵥ y) ≠ 0) :
    ∃ G, D.ComplexAnalyticNs154 G ∧ (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.ArtinGaloisNs1316 M (b * n.factorial * W * w) f →
      CoreArithmeticStepNs2 D Γ 1 (T * W * w) fun y => G y ^ w * f (submoduleMatrixMatrixDef_2 α *ᵥ y + z) := by
  choose g g1 g2 using polynomial_rings_iff_lem_218
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_lem_1160 cn (h.mem _ mvpoly_poly_coeff_le_lem_62)
  have G : ((fun y => u (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) ^ (b * n.factorial * W) * ∏ j, (fun y => g j (submoduleMatrixMatrixDef_2 (π j) *ᵥ y)) ^ (T - a j * n.factorial)) ∈
      CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D := mul_mem (pow_mem (h.IsNormAbsExistsPred8 tensorKronecker u1) _) (prod_mem fun j _ => pow_mem (matrix_linear_mem_lem_1300 (c.h j) (c.b j) (g1 j).1) _)
  refine ⟨_, G.1, fun y m => ?_, fun w f p => matrix_linear_eq_lem_2540.2 ⟨mul_mem (s := CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 D) (pow_mem G w) (h.IsNormAbsExistsPred8 tensorKronecker p.1), fun β i y hy => ?_⟩⟩
  · simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
    exact mul_ne_zero (pow_ne_zero _ (core_arithmetic_eq_lem_20322 _ (h.mem y (s m))).1) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (g2 j y m))
  choose δ d r γ core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 using (t β i).2
  obtain ⟨β', mvpoly_poly_eq_lem_1986, x, hx, e1, e2, matrix_linear_eq_lem_9940⟩ := all c h.complex_analytic_prop_lem_56 cn (K := D'.core_arithmetic_eq_of_matrix_lem_476 M) (fun β i => det_eq_lem_310 (la (linear_recurrence_mem_lem_40 _ i))) core_arithmetic_le_lem_4728 d (fun j y hy =>
    mvpoly_poly_eq_lem c h.complex_analytic_prop_lem_56 l (matrix_linear_eq_lem_6312 j) cn sum_eq_lem_2258 rfl (matrixLinearDef_184 j) deriv_norm_integral_le_lem_2 (linear_recurrence_mem_lem_40 _ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 (core_arithmetic_le_lem_4728 j))) (d j) (core_arithmetic_le_lem_2850 j) (core_arithmetic_le_lem_3670 j) hy) hy Finset.univ
  simp only [Finset.mem_univ, if_true] at e1
  obtain rfl : x = arithmeticAction β y := (c.p x hx).symm.trans ((Finset.sum_congr rfl fun j _ => by rw [e1 j]).trans (c.matrix_linear_eq_lem_5134 (t β i).1 r hy).symm)
  replace e2 : artinGaloisDef_1108 ℝ β' *ᵥ (submoduleMatrixMatrixDef_2 α *ᵥ y + z) = submoduleMatrixMatrixDef_2 α *ᵥ arithmeticAction β y + z := e2
  have f1 : f (artinGaloisDef_1108 ℝ β' *ᵥ (submoduleMatrixMatrixDef_2 α *ᵥ y + z)) = D'.detDef_26 (IsAbsPropPred2 D' β') _ ^ _ * _ := p.2 β' mvpoly_poly_eq_lem_1986 _ (h.mem y hy)
  have f2 := congrArg (· ^ (b * n.factorial)) ((core_arithmetic_eq_lem_20322 _ (h.mem y hy)).2 _ (det_eq_lem_310 (la mvpoly_poly_eq_lem_1986)))
  simp only [mul_pow] at f2
  replace f2 := f2.trans (congrArg (· * _) matrix_linear_eq_lem_9940)
  have linear_recurrence_eq_lem_228 := fun j => (g1 j).2 _ (d j) _ (artinGaloisDef_8 (c.h j) hy)
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, e1, linear_recurrence_eq_lem_228, c.prod_eq_lem_448 r hy, ← e2, f1]
  simp only [matrix_eq_lem_1990, IsCardProdExistsPred12] at f2 ⊢
  generalize D'.detDef_26 _ (submoduleMatrixMatrixDef_2 α *ᵥ y + z) = J at f2 ⊢
  have linear_recurrence_eq_lem_836 : ∀ v : Fin m → ℂ, (∏ j, v j ^ (a j * n.factorial)) ^ W * ∏ j, (v j ^ W) ^ (T - a j * n.factorial) = (∏ j, v j) ^ (T * W) :=
    fun v => by
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [pow_right_comm, ← pow_add, Nat.add_sub_cancel' (sum_mem_lem_1264 j), ← pow_mul, mul_comm]
  rw [pow_mul J _ w, pow_mul _ (T * W) w, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← linear_recurrence_eq_lem_836]
  simp only [mul_pow _ (g _ _), Finset.prod_mul_distrib]
  rw [mul_right_comm (u _ ^ _), pow_mul (u _) _ W, pow_mul J _ W, ← mul_pow, f2]
  congr 2
  ring
end PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs1426
