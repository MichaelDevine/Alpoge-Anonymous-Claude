import Proofs.PolynomialRings.PolynomialRingsNs58MatrixLinearEq
import Proofs.MatrixLinear.PolynomialRingsNs58NormLePred22

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem inj_eq_lem_324 : artin_galois_mem_lem_1100 (1 : AbelianHeightsNs14 (g + r) ℤ) = 1 :=
  Matrix.submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)
def hat (H : MatrixLinearNs44) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (r : ℕ) : Subgroup (IsMultiplicativeSpectrumPoint (g + r)) where
  carrier := {γ | MatrixLinearNs1276 γ ∧ ∃ γ₀ ∈ Γ, γ₀.1 = artin_galois_mem_lem_1100 γ.1}
  one_mem' := ⟨MatrixLinearNs1276.mvpoly_poly_eq_lem, 1, Γ.one_mem, inj_eq_lem_324.symm⟩
  mul_mem' := by
    rintro γ δ ⟨a, γ₀, x, e⟩ ⟨b, δ₀, y, e'⟩
    exact ⟨MatrixLinearNs1276.mul a b, _, Γ.mul_mem x y, by rw [H.matrix_linear_eq_lem_5092 b a, ← e, ← e']; rfl⟩
  inv_mem' := by
    rintro γ ⟨a, γ₀, x, e⟩
    obtain ⟨δ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 (MatrixLinearNs1276.core_arithmetic_eq_lem_90 a)
    have : δ₀ * γ₀ = 1 := Subtype.ext (by
      rw [show (δ₀ * γ₀).1 = δ₀.1 * γ₀.1 from rfl, e, ← H.matrix_linear_exists_lem_938 d, ← H.matrix_linear_eq_lem_5092 a (MatrixLinearNs1276.core_arithmetic_eq_lem_90 a), inv_mul_cancel]
      exact inj_eq_lem_324)
    exact ⟨MatrixLinearNs1276.core_arithmetic_eq_lem_90 a, δ₀, by rw [eq_inv_of_mul_eq_one_left this]; exact Γ.inv_mem x, (H.matrix_linear_exists_lem_938 d).symm⟩
theorem matrix_linear_mem_lem_1040 (H : MatrixLinearNs44) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {N : ℕ} (hN : ∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 N γ.1 1 → γ ∈ Γ) {γ : IsMultiplicativeSpectrumPoint (g + r)}
    (p : MatrixLinearNs1276 γ) (h : TensorLiouvilleNs68 N (artin_galois_mem_lem_1100 γ.1) 1) : γ ∈ hat H Γ r := by
  obtain ⟨γ₀, b, c, d⟩ := H.matrix_linear_exists_lem_22 p
  exact ⟨p, γ₀, hN _ (by rwa [← H.matrix_linear_exists_lem_938 d]), (H.matrix_linear_exists_lem_938 d).symm⟩
theorem matrix_linear_prop_lem_734 (H : MatrixLinearNs44) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {N : ℕ} (MatrixLinearNs996 : 0 < N) (hN : ∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 N γ.1 1 → γ ∈ Γ) :
    IsMatrixLinearExistsPred32 (hat H Γ r) :=
  ⟨fun _ h => h.1, N, MatrixLinearNs996, fun γ p h => matrix_linear_mem_lem_1040 H hN p fun i j => by rw [← inj_eq_lem_324 (r := r)]; exact h _ _⟩
theorem matrix_linear_le_lem_1524 (H : MatrixLinearNs44) (coreArithmeticDef_2492 : DetStruct g (n + 1) M 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {N : ℕ}
    (hN : ∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 N γ.1 1 → γ ∈ Γ) (val_iff_lem_160 : N ∣ M) : artin_galois_eq_lem_4852 g (n + 1) M ≤ hat H Γ (n + 1) := fun δ h =>
  matrix_linear_mem_lem_1040 H hN ((coreArithmeticDef_2492.mem δ).1 h).1 (PolynomialRingsNs244.matrix_linear_eq_lem_9064 (val_iff_lem_160.mul_left 2)
    ((coreArithmeticDef_2492.polynomial_rings_prop_of_mvpoly_poly_lem_702 δ h).1.resolve_right fun a => n.succ_ne_zero a.1))

def matrixLinearDef_10 (T : ArtinGaloisNs1088 (g + (n + 1))) : Fin g → ℂ := fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)
theorem matrix_linear_eq_lem_13322 (τ : ArtinGaloisNs1088 g) (V : MatrixLinearNs2262 g (n + 1) ℝ) (s : ArtinGaloisNs1088 (n + 1)) : matrixLinearDef_10 (IsConvexMeasureExistsPred2 τ V s) = convex_measure_exists_lem_240 τ fun i => V i 0 := by
  funext i
  simp only [matrixLinearDef_10, IsConvexMeasureExistsPred2, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
  rfl
theorem matrix_linear_eq_lem_8770 (τ : ArtinGaloisNs1088 g) (V : MatrixLinearNs2262 g (n + 1) ℝ) (s : ArtinGaloisNs1088 (n + 1)) :
    IsConvexMeasureExistsPred2 τ V s (Fin.natAdd g 0) (Fin.natAdd g 0) = s 0 0 - matrixLinearDef_44 τ fun i => V i 0 := by
  have a : ((matrixMatrixDef_14 V.toRows₂)ᵀ * (matrixDef_792 τ * matrixMatrixDef_14 V)) 0 0 = matrixLinearDef_44 τ fun i => V i 0 := rfl
  have b : ((matrixDef_792 τ * matrixMatrixDef_14 V)ᵀ * matrixMatrixDef_14 V.toRows₂) 0 0 = matrixLinearDef_44 τ fun i => V i 0 := dotProduct_comm _ _
  simp only [IsConvexMeasureExistsPred2, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, a, b, smul_eq_mul]
  ring
theorem tensor_liouville_eq_lem_242 (a b : ℂ) : complexAnalyticDef_42 (a + b) = complexAnalyticDef_42 a * complexAnalyticDef_42 b := PolynomialRingsNs244.artin_galois_eq_lem_10166 a b
def scheme_eq_lem_284 (m : ℕ) (f : ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ) (T : ArtinGaloisNs1088 (g + (n + 1))) : ℂ :=
  f (tau_2 T) (matrixLinearDef_10 T) * complexAnalyticDef_42 (m * T (Fin.natAdd g 0) (Fin.natAdd g 0))
theorem matrix_linear_eq_lem_13258 (H : MatrixLinearNs44) (f : ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (V : MatrixLinearNs2262 g (n + 1) ℝ)
    {s : ArtinGaloisNs1088 (n + 1)} (hs : s.IsSymm) : scheme_eq_lem_284 m f (IsConvexMeasureExistsPred2 τ V s) = artinGaloisDef_1574 m f τ (fun i => V i 0) * complexAnalyticDef_42 (m * s 0 0) := by
  rw [scheme_eq_lem_284, H.matrix_linear_mem_lem_1160 hτ V hs, matrix_linear_eq_lem_13322, matrix_linear_eq_lem_8770, artinGaloisDef_1574, mul_assoc, ← tensor_liouville_eq_lem_242]
  congr 2; ring
theorem matrix_linear_eq_lem_6896 (m : ℕ) (S : ArtinGaloisNs1088 (n + 1)) : matrix_linear_eventually_lem_106 ((m : ℚ) • single 0 0 1) S = complexAnalyticDef_42 (m * S 0 0) := by
  have : ((m : ℚ) • single 0 0 1 : MatrixLinearNs1734 (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = single 0 0 (m : ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [matrix_linear_eventually_lem_106, this, trace_single_mul, smul_eq_mul]
theorem matrix_linear_eq_lem_8896 {R : Type} [Field R] (p q : MatrixLinearNs2262 g (n + 1) R) :
    (qᵀ * J (Fin g) R * p) 0 0 = (fun i => q i 0) ⬝ᵥ J (Fin g) R *ᵥ fun i => p i 0 := by
  rw [Matrix.mul_assoc]; rfl
theorem matrix_linear_eq_lem_4686 (H : MatrixLinearNs44) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {f : ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ} (h : IsMatrixDetNormExistsPred8 Γ k m (artinGaloisDef_1574 m f))
    {γ : IsMultiplicativeSpectrumPoint (g + (n + 1))} {γ₀ b κ} (d : CoreArithmeticNs518 γ γ₀ b κ) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (V : MatrixLinearNs2262 g (n + 1) ℝ)
    {s : ArtinGaloisNs1088 (n + 1)} (hs : s.IsSymm) : scheme_eq_lem_284 m f (arithmeticAction γ.1 (IsConvexMeasureExistsPred2 τ V s)) =
      artinGaloisDef_1574 m f (arithmeticAction γ₀.1 τ) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ fun i => V i 0) * complexAnalyticDef_42 (m * s 0 0) := by
  have a := PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ hτ
  have artin_galois_le_lem_2990 : (fun i => submoduleMatrixMatrixDef_2 (matrixLinearDef_836 b) i 0) = fun i => ((b i 0 : ℤ) : ℝ) := by funext i; simp [submoduleMatrixMatrixDef_2, matrixLinearDef_836]
  have e1 : (fun i => (toR (combinatoricsGraphDef_32 γ₀.1) * V + submoduleMatrixMatrixDef_2 (matrixLinearDef_836 b)) i 0) =
      (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ fun i => V i 0) + fun i => ((b i 0 : ℤ) : ℝ) := by rw [← artin_galois_le_lem_2990]; rfl
  obtain ⟨x, hx⟩ : ∃ x : ℤ, κ 0 0 = x := by
    have := d.IsPolyCoeffNatDegNeZeroPred 0 0
    have z : ∀ y : artinGaloisDef_1040 g → ℚ, y ⬝ᵥ J (Fin g) ℚ *ᵥ y = 0 := fun y => by
      simp [J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, mul_comm]
    rw [Matrix.sub_apply, Matrix.smul_apply, matrix_linear_eq_lem_8896, z, smul_zero, sub_zero] at this
    exact ⟨_, this⟩
  have e2 : mvpolyPolyDef_12 (combinatoricsGraphDef_32 γ₀.1) (matrixLinearDef_836 b) κ V 0 0 =
      x - artinGaloisDef_26 (fun i => ((b i 0 : ℤ) : ℝ)) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ fun i => V i 0) := by
    rw [mvpolyPolyDef_12, matrixLinearDef_962, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, matrix_linear_eq_lem_8896, matrix_linear_eq_lem_8896, artin_galois_le_lem_2990]
    change ((κ 0 0 : ℚ) : ℝ) + (2 : ℝ)⁻¹ * (artinGaloisDef_26 (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ fun i => V i 0) _ -
      artinGaloisDef_26 _ (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ fun i => V i 0)) = _
    rw [hx, sum_eq_lem_88 (fun i => ((b i 0 : ℤ) : ℝ)), Rat.cast_intCast]; ring
  rw [H.polynomial_rings_mem_lem_434 hτ V hs d, matrix_linear_eq_lem_13258 H f a _ (hs.add (matrix_eq_zero_lem_192 (H.matrix_exists_lem_92 _ _ d.IsMatrixSumEqPred2 V))), e1, h.2.1 _ a _ fun i => b i 0,
    Matrix.add_apply, matrixMatrixDef_14, Matrix.map_apply, e2, mul_comm (complexAnalyticDef_42 _), mul_assoc, ← tensor_liouville_eq_lem_242, ← mul_one (complexAnalyticDef_42 (m * s 0 0)),
    ← show complexAnalyticDef_42 ((m * x : ℤ) : ℂ) = 1 from PolynomialRingsNs244.artin_galois_ne_zero_lem_124 _, ← tensor_liouville_eq_lem_242, artinGaloisDef_26]
  congr 2; push_cast; ring
theorem matrix_linear_prop_lem_2182 (H : MatrixLinearNs44) (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {f : ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ} (h : DiffOnDiffStruct2 Γ k m f) :
    MatrixStruct34 (hat H Γ (n + 1)) k ((m : ℚ) • single 0 0 1) (scheme_eq_lem_284 m f) := by
  have j := (((complex_analytic_eq_of_nat_deg_lem g).2 Γ k m f).1 h).2
  refine ⟨(h.holo.comp (f := fun T : Fin (g + (n + 1)) → Fin (g + (n + 1)) → ℂ =>
    (fun i j => T (Fin.castAdd _ i) (Fin.castAdd _ j), fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)))
    (by fun_prop) fun T t => t.2).mul (by simp only [complexAnalyticDef_42, Matrix.of_apply]; fun_prop), ?_, fun T t S s => ?_,
    fun γ p c c0 => ?_⟩
  · rintro γ ⟨p, γ₁, x, e⟩ T t
    obtain ⟨γ₀, b, κ, d⟩ := H.matrix_linear_exists_lem_22 p
    obtain rfl : γ₁ = γ₀ := Subtype.ext (e.trans (H.matrix_linear_exists_lem_938 d))
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [matrix_linear_eq_lem_4686 H j d hτ V hs, j.1 _ x τ hτ, H.core_arithmetic_eq_lem_76 d, H.matrix_linear_mem_lem_1160 hτ V hs, matrix_linear_eq_lem_13258 H f hτ V hs, mul_assoc]
  · obtain ⟨τ, hτ, V, s', hs, rfl⟩ := H.rep t
    change _ = matrix_linear_eventually_lem_106 _ S * _
    rw [← H.convex_measure_eq_lem_7214 hτ V hs, matrix_linear_eq_lem_13258 H f hτ V hs, matrix_linear_eq_lem_13258 H f hτ V (hs.add s), matrix_linear_eq_lem_6896, Matrix.add_apply, mul_add, tensor_liouville_eq_lem_242]
    ring
  · obtain ⟨γ₀, b, κ, d⟩ := H.matrix_linear_exists_lem_22 p
    obtain ⟨C, hC⟩ := j.2.2 γ₀ c c0
    refine ⟨C, fun T t mvpolyPolyIdealDef_138 => ?_⟩
    have p1 : ((tau_2 T).map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
      convert mvpolyPolyIdealDef_138.submatrix (Fin.castAdd (n + 1)) using 1
      ext i j; simp [tau_2, Matrix.one_apply]
    have p2 := ((H.abelian_heights_eq_lem_2914 g _).1 T t).2.2.1.1 ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef mvpolyPolyIdealDef_138⟩
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [H.matrix_linear_mem_lem_1160 hτ V hs] at p1
    rw [H.matrix_linear_eq_lem_4888 hτ V hs] at p2
    have core_arithmetic_ne_zero_lem_70 : 0 < (s 0 0).im := p2.diag_pos (i := 0)
    have matrix_linear_le_lem_512 : ‖complexAnalyticDef_42 (m * s 0 0)‖ ≤ 1 := by
      have : (2 * Real.pi * I * (m * s 0 0)).re = -(2 * Real.pi * (m * (s 0 0).im)) := by simp
      rw [complexAnalyticDef_42, Complex.norm_exp, this, Real.exp_le_one_iff, neg_nonpos]
      positivity
    rw [matrix_linear_eq_lem_4686 H j d hτ V hs, H.core_arithmetic_eq_lem_76 d, H.matrix_linear_mem_lem_1160 hτ V hs, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) matrix_linear_le_lem_512).trans (hC τ hτ p1 _)

def matrixLinearDef_776 (j : Fin n) : complexAnalyticDef_96 (n + 1) := some ⟨(j.succ, j.succ), le_rfl⟩
theorem matrix_linear_lt_lem_350 {K : Type} [DivisionRing K] (j : Fin n) : (fun i => (suppCoeffDef (matrixLinearDef_776 j) i : K)) = Pi.single j.succ 1 := by
  funext i
  simp only [suppCoeffDef, matrixLinearDef_776, Option.elim, or_self, Pi.single_apply]
  split_ifs <;> simp
theorem matrix_linear_eq_lem_604 (j : Fin n) (S : ArtinGaloisNs1088 (n + 1)) : matrix_linear_eventually_lem_106 (core_arithmetic_le_lem_90 (matrixLinearDef_776 j)) S = ex (S j.succ j.succ / 2) := by
  rw [matrix_linear_eq_lem_3278, matrix_linear_lt_lem_350]; simp
theorem matrix_linear_eq_lem_9080 (S : ArtinGaloisNs1088 r) : matrix_linear_eventually_lem_106 (core_arithmetic_le_lem_90 none) S = 1 := by
  rw [show core_arithmetic_le_lem_90 none = (0 : MatrixLinearNs1734 r ℚ) by ext i j; simp [core_arithmetic_le_lem_90, suppCoeffDef], matrix_linear_eq_lem_8746]
theorem matrix_exists_lem_116 (t : ℂ) : (t • single 0 0 1 : ArtinGaloisNs1088 (n + 1)).IsSymm :=
  Matrix.IsSymm.smul (by rw [Matrix.IsSymm, transpose_single]) t
theorem matrix_linear_exists_lem_648 (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) {p : matrixLinearDef_306 g n} (h : p ∈ convex_measure_eq_lem g n) : ∃ v, p.2.1 = convex_measure_exists_lem_240 p.1 v ∧
    sumDef_8 p = IsConvexMeasureExistsPred2 p.1 (IsNormLePred22 n v) (matrixLinearDef_900 p.2.2 + matrixLinearDef_44 p.1 v • single 0 0 1) ∧ (matrixLinearDef_900 p.2.2 + matrixLinearDef_44 p.1 v • single 0 0 1).IsSymm := by
  obtain ⟨τ, z, y⟩ := p
  obtain ⟨v, rfl⟩ := ((complex_analytic_eq_of_nat_deg_lem g).1 τ h.1).1 z
  exact ⟨v, rfl, matrix_linear_eq_lem_1898 τ v y, (isSymm_diagonal _).add (matrix_exists_lem_116 _)⟩
theorem matrix_linear_mem_lem_2706 (H : MatrixLinearNs44) (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) {p : matrixLinearDef_306 g n} (h : p ∈ convex_measure_eq_lem g n) : sumDef_8 p ∈ absDef_574 g (n + 1) ∧ tau_2 (sumDef_8 p) = p.1 := by
  obtain ⟨v, -, e, s⟩ := matrix_linear_exists_lem_648 complex_analytic_eq_of_nat_deg_lem h
  rw [e]; exact ⟨H.convex_measure_mem_lem_12 h.1 _ s, H.matrix_linear_mem_lem_1160 h.1 _ s⟩
theorem matrix_linear_eq_lem_11192 (H : MatrixLinearNs44) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) {p : matrixLinearDef_306 g n} (h : p ∈ convex_measure_eq_lem g n) (x : MatrixLinearNs1568 g M) (j : Fin n) :
    co M (sumDef_8 p) (matrixLinearDef_776 j, x) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p.1 x * p.2.2 j := by
  obtain ⟨v, -, e, s⟩ := matrix_linear_exists_lem_648 complex_analytic_eq_of_nat_deg_lem h
  have t0 := H.convex_measure_mem_lem_12 h.1 (0 : MatrixLinearNs2262 g (n + 1) ℝ) isSymm_zero
  have linear_recurrence_eq_lem_96 := (complex_analytic_eq_lem_226 (M := M) mvpoly_poly_eq_lem_1986 t0 (none, x)).symm.trans (matrix_linear_eq_lem_7618 mvpoly_poly_eq_lem_1986 t0 x)
  rw [matrix_linear_eq_lem_9080, mul_one, H.matrix_linear_eq_lem_10856 h.1 _ isSymm_zero, H.matrix_linear_mem_lem_1160 h.1 _ isSymm_zero, Matrix.zero_mulVec] at linear_recurrence_eq_lem_96
  have z : IsNormLePred22 n v *ᵥ Pi.single j.succ 1 = 0 := by funext i; simp [IsNormLePred22]
  have w : (matrixLinearDef_900 p.2.2 + matrixLinearDef_44 p.1 v • single 0 0 1 : ArtinGaloisNs1088 (n + 1)) j.succ j.succ = log (p.2.2 j) / (Real.pi * I) := by
    simp [matrixLinearDef_900, (Fin.succ_ne_zero j).symm]
  rw [e, complex_analytic_eq_lem_226 mvpoly_poly_eq_lem_1986 (H.convex_measure_mem_lem_12 h.1 _ s), H.matrix_linear_mem_lem_1160 h.1 _ s, H.matrix_linear_eq_lem_10856 h.1 _ s, H.matrix_linear_eq_lem_4888 h.1 _ s, matrix_linear_lt_lem_350, z, matrix_linear_eq_lem_604, w, linear_recurrence_eq_lem_96]
  congr 1
  rw [ex]
  refine Eq.trans (congrArg exp ?_) (exp_log (h.2 j))
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
theorem matrix_linear_eq_lem_10696 (H : MatrixLinearNs44) (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) (f : ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ) {p : matrixLinearDef_306 g n} (h : p ∈ convex_measure_eq_lem g n) :
    scheme_eq_lem_284 m f (sumDef_8 p) = f p.1 p.2.1 := by
  obtain ⟨v, a, e, s⟩ := matrix_linear_exists_lem_648 complex_analytic_eq_of_nat_deg_lem h
  have w : (matrixLinearDef_900 p.2.2 + matrixLinearDef_44 p.1 v • single 0 0 1 : ArtinGaloisNs1088 (n + 1)) 0 0 = matrixLinearDef_44 p.1 v := by simp [matrixLinearDef_900]
  rw [e, matrix_linear_eq_lem_13258 H f h.1 _ s, w, a]
  change artinGaloisDef_1574 m f p.1 v * _ = _
  rw [artinGaloisDef_1574, mul_assoc, ← tensor_liouville_eq_lem_242, neg_add_cancel]; simp [complexAnalyticDef_42]
theorem submodule_eq_lem_236 {S : ArtinGaloisNs1088 (n + 1)} (h : S ∈ submoduleMatrixSubmoduleDef ℂ (submoduleDef_44 n)) : ∃ t : ℂ, S = t • single 0 0 1 := by
  refine (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := Submodule.span ℂ {single 0 0 1})).2 ?_ h)).imp
    fun _ => Eq.symm
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hA
  refine Submodule.mem_span_singleton.2 ⟨q, Matrix.ext fun i j => ?_⟩
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem abs_eq_zero_lem_392 (H : MatrixLinearNs44) (st : IsMvpolyPolyExistsPred148) (val_fld_5106 : IsMatrixLinearIffPred6) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (matrixDef_896 : IsDiffOnDiffMatrixLePred) (core_arithmetic_eq_lem_23704 : AbsStruct78) (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) (G : CoreArithmeticNs3170 g M c 𝒯)
    (coreArithmeticDef_2492 : DetStruct g (n + 1) M 𝒯) (D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n)) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {N : ℕ} (MatrixLinearNs996 : 0 < N)
    (hN : ∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 N γ.1 1 → γ ∈ Γ) (val_iff_lem_160 : N ∣ M) {Φ : matrixLinearDef_306 g n → ℂ} (h : Φ ∈ IsSubmoduleAbsSumExistsPred2 Γ n) :
    F.Closed2 (convex_measure_eq_lem g n) (F.polynomial_rings_iff_lem_218 fun p => D.θ (sumDef_8 p)) {p ∈ convex_measure_eq_lem g n | Φ p = 0} := by
  obtain ⟨k, m, s, f, hf, rfl⟩ := h
  obtain ⟨A, hA⟩ : ∃ A, ∀ α ∈ s, ∀ j, α j ≤ A := ⟨∑ α ∈ s, ∑ j, α j, fun α a j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun α : Fin n → ℕ => ∑ j, α j) (fun _ _ => Nat.zero_le _) a)⟩
  obtain ⟨e, e0, core_arithmetic_eq_lem_15206⟩ := wt H st G.polynomial_rings_prop_lem_952 (θ := co (r := n + 1) M) fun T t x => matrix_linear_eq_lem_7618 mvpoly_poly_eq_lem_1986 t x
  refine core_arithmetic_eq_lem_5108 (fun _ h => h.1) fun p hp polynomial_rings_exists_of_coeff_lem_6 => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 G.polynomial_rings_prop_lem_952).2.2.2.1 p.1 hp.1)
  obtain ⟨Ψ, h_eq_hyp_3796, w⟩ : ∃ Ψ : ArtinGaloisNs1088 (g + (n + 1)) → ℂ, (∀ T, Ψ T = ∑ α ∈ s, scheme_eq_lem_284 m (f α) T *
      ∏ j, co M T (matrixLinearDef_776 j, x) ^ α j * co M T (none, x) ^ (A - α j)) ∧ Ψ ∈ CoreArithmeticNs3754 g M (2 * k + n * A) Set.univ := by
    refine ⟨∑ α ∈ s, scheme_eq_lem_284 m (f α) * ∏ j, (fun T => co M T (matrixLinearDef_776 j, x)) ^ α j * (fun T => co M T (none, x)) ^ (A - α j),
      fun T => by simp, Submodule.sum_mem _ fun α a => ?_⟩
    have := (matrix_linear_prop_lem_2574 H G (matrix_linear_prop_lem_734 H MatrixLinearNs996 hN) (matrix_linear_prop_lem_2182 H complex_analytic_eq_of_nat_deg_lem (hf α a))).mul (SchemesCurvesNs410.sum_prod_mem_of_mvpoly_poly_lem Finset.univ fun j =>
      ((matrix_linear_eq_lem_2390 H mvpoly_poly_eq_lem_1986 G coreArithmeticDef_2492 (matrixLinearDef_776 j, x)).pow (α j)).mul ((matrix_linear_eq_lem_2390 H mvpoly_poly_eq_lem_1986 G coreArithmeticDef_2492 (none, x)).pow (A - α j)))
    rw [show ∑ j, (α j * 1 + (A - α j) * 1) = n * A by simp [hA α a]] at this
    exact this.submoduleAbsDef trivial
  have sc : ∀ (t : ℂ) (α : Fin n → ℕ), α ∈ s → ∀ (y : Fin n → ℂ) (u : ℂ),
      ∏ j, (t * y j) ^ α j * (t * u) ^ (A - α j) = t ^ (n * A) * ∏ j, y j ^ α j * u ^ (A - α j) := fun t α a y u => by
    rw [mul_comm n, pow_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (hA α a j)]
  have c1 := abs_eq_zero_lem_416 mvpoly_poly_eq_lem_1986 matrixDef_896 G coreArithmeticDef_2492 (matrix_linear_mem_lem_1442 matrix_linear_mem_lem_1470 (d := 0) w e) fun T t T' t' u hu => by
    obtain ⟨y, hy⟩ := (coreArithmeticDef_2492.off T' t').2 none
    obtain ⟨δ, a, rfl⟩ := coreArithmeticDef_2492.sep T t T' t' ⟨u, fun z => hy (by rw [hu, z, zero_smul]; rfl), hu⟩
    have linear_recurrence_eq_lem_486 : Ψ (arithmeticAction δ.1 T) = (den δ.1 T).det ^ k * u ^ (n * A) * Ψ T := by
      rw [h_eq_hyp_3796, h_eq_hyp_3796, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α b => ?_
      simp only [hu, Pi.smul_apply, smul_eq_mul]
      rw [sc u α b, (matrix_linear_prop_lem_2182 H complex_analytic_eq_of_nat_deg_lem (hf α b)).inv δ (matrix_linear_le_lem_1524 H coreArithmeticDef_2492 hN val_iff_lem_160 a) T t]; ring
    rw [Pi.pow_apply, Pi.pow_apply, linear_recurrence_eq_lem_486, mul_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul,
      ← core_arithmetic_eq_lem_15206 δ ((coreArithmeticDef_2492.mem δ).1 a).1 ((coreArithmeticDef_2492.mem δ).1 a).2 T t u hu]
    ring
  have q := ((core_arithmetic_eq_lem_23704 g _ M c 𝒯 G _ D).2.1 ⊤).2.1 {T ∈ absDef_574 g (n + 1) | (Ψ ^ e) T = 0}
  rw [Subfield.coe_top] at q
  have c2 := ideal_prime_eq_zero_lem (σ := sumDef_8) (fun p h => (matrix_linear_mem_lem_2706 H complex_analytic_eq_of_nat_deg_lem h).1) (q.2 ⟨c1, fun T t => by
    rw [(((val_fld_5106 g _).2.2 T t.1).2.2.2.2.2 _ D.symm).2.2.2]
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨u, rfl⟩ := submodule_eq_lem_236 hS
    have linear_recurrence_eq_lem_486 : Ψ (T + IsMatrixCoeffMatrixEqZeroPred g (u • single 0 0 1)) =
        matrix_linear_eventually_lem_106 (r := n + 1) ((m : ℚ) • single 0 0 1) (u • single 0 0 1) * Ψ T := by
      have a : ∀ j, co M (T + IsMatrixCoeffMatrixEqZeroPred g (u • single 0 0 1)) (matrixLinearDef_776 j, x) = co M T (matrixLinearDef_776 j, x) := fun j => by
        rw [(matrix_linear_eq_lem_2390 H mvpoly_poly_eq_lem_1986 G coreArithmeticDef_2492 (matrixLinearDef_776 j, x)).idx T t.1 _ (matrix_exists_lem_116 u), matrix_linear_eq_lem_604]
        simp [ex, (Fin.succ_ne_zero j).symm]
      have b : co M (T + IsMatrixCoeffMatrixEqZeroPred g (u • single 0 0 1)) (none, x) = co M T (none, x) := by
        rw [(matrix_linear_eq_lem_2390 H mvpoly_poly_eq_lem_1986 G coreArithmeticDef_2492 (none, x)).idx T t.1 _ (matrix_exists_lem_116 u), matrix_linear_eq_lem_9080, one_mul]
      rw [h_eq_hyp_3796, h_eq_hyp_3796, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α y => ?_
      simp only [a, b]
      rw [(matrix_linear_prop_lem_2182 H complex_analytic_eq_of_nat_deg_lem (hf α y)).index T t.1 _ (matrix_exists_lem_116 u), mul_assoc]; rfl
    refine ⟨(H.artin_galois_exists_lem_268 t.1 (matrix_exists_lem_116 u)).1, ?_⟩
    rw [Pi.pow_apply, linear_recurrence_eq_lem_486, mul_pow]
    exact mul_eq_zero_of_right _ t.2⟩)
  have ev : ∀ p ∈ convex_measure_eq_lem g n, Ψ (sumDef_8 p) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p.1 x ^ (n * A) * ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j :=
    fun p h => by
      rw [h_eq_hyp_3796, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α a => ?_
      have := sc (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p.1 x) α a p.2.2 1
      simp only [mul_one, one_pow] at this
      simp only [matrix_linear_eq_lem_11192 H mvpoly_poly_eq_lem_1986 complex_analytic_eq_of_nat_deg_lem h, matrix_linear_eq_lem_7618 mvpoly_poly_eq_lem_1986 (matrix_linear_mem_lem_2706 H complex_analytic_eq_of_nat_deg_lem h).1, (matrix_linear_mem_lem_2706 H complex_analytic_eq_of_nat_deg_lem h).2]
      rw [this, matrix_linear_eq_lem_10696 H complex_analytic_eq_of_nat_deg_lem _ h]; ring
  obtain ⟨φ, a, b, d⟩ := polynomial_rings_exists_lem_650 c2 hp fun z => polynomial_rings_exists_of_coeff_lem_6 ⟨hp, by
    have := z.2.2
    rw [Pi.pow_apply, ev p hp] at this
    exact (mul_eq_zero.1 (pow_eq_zero_iff e0.ne' |>.1 this)).resolve_left (pow_ne_zero _ hx)⟩
  refine ⟨φ, a, fun t ht => b t ⟨ht.1, (matrix_linear_mem_lem_2706 H complex_analytic_eq_of_nat_deg_lem ht.1).1, ?_⟩, d⟩
  have z : ∑ α ∈ s, f α t.1 t.2.1 * ∏ j, t.2.2 j ^ α j = 0 := ht.2
  rw [Pi.pow_apply, ev t ht.1, z, mul_zero, zero_pow e0.ne']

end OptimalSubvarieties.PolynomialRingsNs58
