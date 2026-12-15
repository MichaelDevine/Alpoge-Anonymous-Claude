import Proofs.WittSubspace.ArtinGaloisNs298ConvexMeasureSites
import Proofs.WittSubspace.ProjectiveVarietiesArtinGaloisNs40
import Proofs.ArtinGalois.TArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.ProjectiveVarieties
open Matrix Complex MvPolynomial Filter Topology
open MatrixLinearNs2372 OptimalSubvarieties MatrixLinearNs2372.MatrixLinearNs1854.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev W (g r : ℕ) := AbelianHeightsNs14 g ℝ × MatrixLinearNs2262 g r ℝ × MatrixLinearNs1734 r ℝ
def MatrixLinearNs100 (w : W g r) (T : ArtinGaloisNs1088 (g + r)) : Prop := T ∈ absDef_574 g r ∧ IsMatrixLinearEqZeroPred28 w.1 (tau_2 T) ∧ polynomial_rings_eq_lem_2610 T = w.2.1 ∧ matrixLinearDef_1370 T = matrixMatrixDef_14 w.2.2
abbrev MatrixLinearNs1282 (G : ℕ) := Unit ⊕ EuclideanPlaneR2 G
def matrixDef {G : ℕ} (x : MatrixLinearNs1282 G → ℂ) : ArtinGaloisNs1088 G := of fun i j => x (.inr (i, j))
def ComplexAnalyticNs60 (w u : W g r) (d : ℂ) (T : ArtinGaloisNs1088 (g + r)) : Prop :=
  (matrixDef_792 0 + -(tau_2 T * fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g))) * (matrixMatrixDef_14 w.1 + d • matrixMatrixDef_14 u.1) * (matrixDef_106 0 + fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) * tau_2 T) = (0 : ArtinGaloisNs1088 g) ∧ Tᵀ = T ∧
    submoduleDef_176 T = (matrixDef_792 0 + -(tau_2 T * fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g))) * (matrixMatrixDef_14 w.2.1 + d • matrixMatrixDef_14 u.2.1) ∧
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + (2 : ℂ)⁻¹ • ((matrixMatrixDef_14 w.2.1.toRows₂ + d • matrixMatrixDef_14 u.2.1.toRows₂)ᵀ * submoduleDef_176 T +
      (submoduleDef_176 T)ᵀ * (matrixMatrixDef_14 w.2.1.toRows₂ + d • matrixMatrixDef_14 u.2.1.toRows₂)) = matrixMatrixDef_14 w.2.2 + d • matrixMatrixDef_14 u.2.2

theorem abs_eq_lem_976 (w u : W g r) : CutOutInWeight 3 {x | ComplexAnalyticNs60 w u (x (.inl ())) (matrixDef x)} := by
  have a : ArtinGaloisNs40 1 fun x => tau_2 (matrixDef (G := g + r) x) := ArtinGaloisNs40.polynomialRingsDef_42 _
  have b : ArtinGaloisNs40 1 fun x => submoduleDef_176 (matrixDef (G := g + r) x) := ArtinGaloisNs40.polynomialRingsDef_42 _
  have c : ArtinGaloisNs40 1 fun x => matrixDef (G := g + r) x := ArtinGaloisNs40.polynomialRingsDef_42 _
  have e : ArtinGaloisNs40 1 fun x => (matrixDef (G := g + r) x).submatrix (Fin.natAdd g) (Fin.natAdd g) := ArtinGaloisNs40.polynomialRingsDef_42 _
  have l := (ArtinGaloisNs40.const (matrixDef_792 0)).add (a.mul (ArtinGaloisNs40.const (k := 0) (fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g)))).mvpoly_poly_eq_lem_14
  exact (((l.mul (ArtinGaloisNs40.matrix_linear_prop_of_mvpoly_poly_lem_16 _ _ _)).mul ((ArtinGaloisNs40.const _).add ((ArtinGaloisNs40.const (k := 0) _).mul a))).core_arithmetic_prop_lem_2 (ArtinGaloisNs40.const _)).core_arithmetic_eq_lem_264
    ((c.mvpoly_poly_eq_lem_4.mono.core_arithmetic_prop_lem_2 c.mono).core_arithmetic_eq_lem_264 ((b.mono.core_arithmetic_prop_lem_2 (l.mul (ArtinGaloisNs40.matrix_linear_prop_of_mvpoly_poly_lem_16 _ _ _)).mono).core_arithmetic_eq_lem_264 ((e.mono.add
      ((((ArtinGaloisNs40.matrix_linear_prop_of_mvpoly_poly_lem_16 _ _ _).mvpoly_poly_eq_lem_4.mul b).add (b.mvpoly_poly_eq_lem_4.mul (ArtinGaloisNs40.matrix_linear_prop_of_mvpoly_poly_lem_16 _ _ _))).smul _).mono).core_arithmetic_prop_lem_2 (ArtinGaloisNs40.matrix_linear_prop_of_mvpoly_poly_lem_16 _ _ _).mono)))

theorem polynomial_rings_iff_lem_136 (h1 : coefficientNorm) (core_arithmetic_le_lem_1308 : IsMatrixLinearIffPred138) (w u : W g r) (s : ℝ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    ComplexAnalyticNs60 w u s T ↔ MatrixLinearNs100 (w + s • u) T := by
  have e : ∀ {m n : Type} (A B : Matrix m n ℝ), matrixMatrixDef_14 A + (s : ℂ) • matrixMatrixDef_14 B = matrixMatrixDef_14 (A + s • B) := fun A B => by
    ext; simp [matrixMatrixDef_14]
  have matrix_linear_le_lem_2040 : matrixDef_792 0 + -(tau_2 T * fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g)) = matrixDef_792 (tau_2 T) := by rw [mul_fromCols]; ext i (j | j) <;> simp [matrixDef_792]
  have polynomial_rings_le_lem_1078 : matrixDef_106 0 + fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) * tau_2 T = matrixDef_106 (tau_2 T) := by rw [fromRows_mul]; ext (i | i) j <;> simp [matrixDef_106]
  have z : ∀ (τ : ArtinGaloisNs1088 g) (v : MatrixLinearNs2262 g r ℝ) S, submoduleDef_176 (IsConvexMeasureExistsPred2 τ v S) = matrixDef_792 τ * matrixMatrixDef_14 v := fun τ v S => by ext; simp [submoduleDef_176, IsConvexMeasureExistsPred2]
  have k : ∀ v, submoduleDef_176 T = matrixDef_792 (tau_2 T) * matrixMatrixDef_14 v ↔ polynomial_rings_eq_lem_2610 T = v := fun v => ⟨fun h => by
    obtain ⟨-, a, b, -⟩ := (core_arithmetic_le_lem_1308 g r).2.1 (tau_2 T) hT.2 v 0 isSymm_zero
    rw [← b, polynomial_rings_eq_lem_2610, polynomial_rings_eq_lem_2610, a, z, h], fun h => by rw [← h, ← z _ _ (matrixLinearDef_1370 T), ((core_arithmetic_le_lem_1308 g r).1 T hT).1]⟩
  rw [ComplexAnalyticNs60, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, e, e, e, e, k]
  refine ⟨fun h => ⟨hT, (matrix_linear_iff_lem_730 h1 hT.2).2 h.1, h.2.2.1, ?_⟩, fun h => ⟨(matrix_linear_iff_lem_730 h1 hT.2).1 h.2.1, hT.1, h.2.2.1, ?_⟩⟩
  · rw [matrixLinearDef_1370, h.2.2.1]; exact h.2.2.2
  · have := h.2.2.2
    rwa [matrixLinearDef_1370, h.2.2.1] at this

theorem matrix_card_abs_le_lem_8 (p q : MatrixLinearNs2262 g r ℝ) : (matrixLinearDef_962 p q).IsSymm := by
  simp only [matrixLinearDef_962, IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel
theorem core_arithmetic_prop_lem_2660 (h1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {a c : ℝ} (q : ∀ i k, |matrixMatrixDef_250 τ i k| ≤ a) (c0 : 0 < c) (ha : a ≤ c)
    (hc : Fintype.card (artinGaloisDef_1040 g) * a ≤ c) : ConvexMeasureNs1494 c⁻¹ (matrixMatrixDef_250 τ) fun _ => 1 := by
  refine ⟨isHermitian_iff_isSymm.1 ((h1 g).1 τ h).2.2.1.1, fun _ => one_pos,
    fun i k => inv_mul_le_one_of_le₀ ((q i k).trans ha) c0.le, fun m => ?_⟩
  have := (matrix_linear_prop_of_card_abs_lem_2 h1 h (fun i k => matrix_linear_eq_lem_8776 τ ▸ (combinatorics_graph_le_lem_1412 q i k).1) c0 hc).2.dotProduct_mulVec_nonneg m
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, sub_nonneg] at this
  simp only [one_mul, sq]
  exact this
theorem matrix_linear_eq_lem_11196 (h2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (hs : (matrixMatrixDef_250 (arithmeticAction γ.1 τ)).IsSymm) :
    matrixMatrixDef_250 τ * matrixMatrixDef_80 γ⁻¹.1 = (matrixMatrixDef_250 (arithmeticAction γ.1 τ) * matrixMatrixDef_80 γ.1)ᵀ := by
  have core_arithmetic_le_lem_2850 : (matrixMatrixDef_80 γ.1)ᵀ * J (Fin g) ℝ * matrixMatrixDef_80 γ.1 = J (Fin g) ℝ := by
    have := congrArg matrixMatrixDef_80 (SymplecticGroup.mem_iff'.1 γ.2)
    rw [matrix_eq_lem_2440, matrix_eq_lem_2440, ← core_arithmetic_eq_lem_9436 (J _ _), abs_lt_lem_476, matrix_abs_lt_lem_42] at this
    exact this
  rw [transpose_mul, hs.eq, matrixMatrixDef_250, matrixMatrixDef_250, matrix_linear_eq_lem_13876 h2 γ h]
  linear_combination (norm := noncomm_ring) core_arithmetic_le_lem_2850 * artinGaloisDef_132 τ * matrixMatrixDef_80 γ⁻¹.1
theorem abs_le_lem_624 : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := fun i k => by
  simpa only [mul_one] using (combinatorics_graph_le_lem_1412 (A := 1) (a := 1) (fun i k => by rw [one_apply]; split_ifs <;> simp) i k).1

variable (f : MatrixLinearNs1854.Frame) (sqrtNormIntegralDef : IsMatrixLinearIffPred122) (core_arithmetic_le_lem_1308 : IsMatrixLinearIffPred138)
include f core_arithmetic_le_lem_1308

theorem polynomial_rings_mem_lem_434 {γ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ : IsMultiplicativeSpectrumPoint g} {b c} (hc : c.IsSymm) (e : combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ₀.1) b c) {T : ArtinGaloisNs1088 (g + r)}
    (hT : T ∈ absDef_574 g r) : arithmeticAction γ.1 T ∈ absDef_574 g r ∧ tau_2 (arithmeticAction γ.1 T) = arithmeticAction γ₀.1 (tau_2 T) ∧
      polynomial_rings_eq_lem_2610 (arithmeticAction γ.1 T) = matrixMatrixDef_80 γ₀.1 * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b ∧
      matrixLinearDef_1370 (arithmeticAction γ.1 T) = matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (matrixMatrixDef_80 γ₀.1 * polynomial_rings_eq_lem_2610 T)) := by
  obtain ⟨a1, a2, -⟩ := (core_arithmetic_le_lem_1308 g r).1 T hT
  have s := ((f.hL2 g).2.1 γ₀).1
  have := ((core_arithmetic_le_lem_1308 g r).2.1 _ hT.2 (polynomial_rings_eq_lem_2610 T) _ a2).2.2.2.2 _ s b c hc
  rw [show T.submatrix _ _ = tau_2 T from rfl, a1, ← e, ← (f.hL2 _).1, ← (f.hL2 _).1, core_arithmetic_eq_lem_9436] at this
  rw [this]
  refine ((core_arithmetic_le_lem_1308 g r).2.1 _ ((f.hL2 g).1 _ _ ▸ (((f.hL2 g).2.2.2 _ s).2 _ hT.2).1) _ _ (a2.add (IsSymm.map
    ((hc.map _).add (IsSymm.smul ?_ _)) _))).imp_right (And.imp_right (And.imp_right And.left))
  exact matrix_card_abs_le_lem_8 _ _

include sqrtNormIntegralDef
omit f core_arithmetic_le_lem_1308 in
theorem polynomial_rings_eq_lem_670 {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) {γ₀ b c} (e : combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 γ₀ b c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', s, e'⟩ := (((sqrtNormIntegralDef g r).1 ℚ).1 _).1 ((sqrtNormIntegralDef g r).2.2.1 γ h).1
  have k := (reindex _ _).injective (e.symm.trans e')
  rw [fromBlocks_inj, fromBlocks_inj] at k
  obtain rfl := (fromCols_inj k.2.1).2
  rwa [sub_left_injective k.2.2.2.2.1]

theorem move {γ : IsMultiplicativeSpectrumPoint (g + r)} (h : MatrixLinearNs1276 γ) (w u : W g r) : ∃ w' u' : W g r, ∀ s : ℝ, ∀ T ∈ absDef_574 g r,
    MatrixLinearNs100 (w' + s • u') (arithmeticAction γ.1 T) ↔ MatrixLinearNs100 (w + s • u) T := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (sqrtNormIntegralDef g r).2.2.1 γ h
  have hc := polynomial_rings_eq_lem_670 sqrtNormIntegralDef h e
  generalize b.map (Int.cast : ℤ → ℚ) = b, (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c at e hc
  refine ⟨(matrixMatrixDef_80 γ₀.1 * w.1 * matrixMatrixDef_80 γ₀⁻¹.1, matrixMatrixDef_80 γ₀.1 * w.2.1 + submoduleMatrixMatrixDef_2 b, w.2.2 + (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b)
    (matrixMatrixDef_80 γ₀.1 * w.2.1))), (matrixMatrixDef_80 γ₀.1 * u.1 * matrixMatrixDef_80 γ₀⁻¹.1, matrixMatrixDef_80 γ₀.1 * u.2.1, u.2.2 + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b)
    (matrixMatrixDef_80 γ₀.1 * u.2.1)), fun s T hT => ?_⟩
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := polynomial_rings_mem_lem_434 f core_arithmetic_le_lem_1308 hc e hT
  have core_arithmetic_le_lem_4728 := matrix_mem_lem_2 γ₀
  have polynomial_rings_le_lem_1056 : artinGaloisDef_132 (tau_2 (arithmeticAction γ.1 T)) = _ := a2 ▸ matrix_linear_eq_lem_13876 f.hL2 γ₀ hT.2
  generalize matrixMatrixDef_80 γ₀.1 = A, matrixMatrixDef_80 γ₀⁻¹.1 = A' at *
  have e1 : polynomial_rings_eq_lem_2610 (arithmeticAction γ.1 T) = A * w.2.1 + submoduleMatrixMatrixDef_2 b + s • (A * u.2.1) ↔ polynomial_rings_eq_lem_2610 T = w.2.1 + s • u.2.1 := by
    rw [a3, add_right_comm, add_left_inj, ← Matrix.mul_smul, ← Matrix.mul_add]
    exact ⟨fun h => by simpa [← Matrix.mul_assoc, core_arithmetic_le_lem_4728] using congrArg (A' * ·) h, congrArg _⟩
  refine and_congr (iff_of_true a1 hT) (and_congr (and_congr (iff_of_true a1.2 hT.2) ?_)
    ((and_congr_left' e1).trans (and_congr_right fun h => ?_)))
  · show _ * (_ + s • _) = (_ + s • _) * _ ↔ artinGaloisDef_132 (tau_2 T) * (_ + s • _) = (_ + s • _) * artinGaloisDef_132 (tau_2 T)
    rw [polynomial_rings_le_lem_1056, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
    generalize w.1 + s • u.1 = t
    change A * artinGaloisDef_132 (tau_2 T) * A' * _ = _ * (A * artinGaloisDef_132 (tau_2 T) * A') ↔ _
    have k : ∀ x y, A * x * A' * (A * y * A') = A * (x * y) * A' := fun x y => by
      linear_combination (norm := noncomm_ring) A * x * core_arithmetic_le_lem_4728 * y * A'
    rw [k, k, (IsUnit.of_mul_eq_one _ core_arithmetic_le_lem_4728).mul_left_inj, (IsUnit.of_mul_eq_one_right _ core_arithmetic_le_lem_4728).mul_right_inj]
  · rw [polynomial_rings_le_lem_1128, h, ← add_left_inj (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (A * (w.2.1 + s • u.2.1)))) (b := matrixLinearDef_1370 T)]
    refine Eq.congr_right ?_
    ext
    simp [matrixMatrixDef_14, matrixLinearDef_962, Matrix.mul_add, Matrix.add_mul]
    ring

theorem SchemesCurvesNs32 {M R : ℕ} (G : CoreArithmeticNs1418.CoreArithmeticNs3170 g M R) (hr : r ≤ R) : ∃ Γ : Finset (IsMultiplicativeSpectrumPoint (g + r)), Γ.card ≤ CoreArithmeticNs1418.E 12 R ∧
    ∀ T ∈ absDef_574 g r, (matrixMatrixDef_250 (tau_2 T)).trace ≤ R → (∀ i j, |polynomial_rings_eq_lem_2610 T i j| ≤ R) → (∀ i j, |(matrixLinearDef_1370 T i j).re| ≤ R) →
      ∃ γ ∈ Γ, MatrixLinearNs1276 γ ∧ IsAbsLePred72 (arithmeticAction γ.1 T) := by
  obtain ⟨hR, hκ⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G
  obtain ⟨c, -, -, mvpoly_poly_eq_lem_1066, c0, hcR, -⟩ := CoreArithmeticNs1418.exp_norm_sum_exists_lem G
  obtain ⟨c', h_le_hyp_11092, c1, witt_subspace_eq_lem_3180⟩ := combinatorics_graph_eq_lem_3918 g c c0 R hR hκ hcR
  have p2 : (0 : ℝ) < CoreArithmeticNs1418.E 2 R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 2))
  obtain ⟨C, h_le_hyp_1686, witt_subspace_le_lem_560⟩ := matrix_abs_le_of_card_lem_2 (κ := artinGaloisDef_1040 g) f.val_fld_3972 (inv_pos.2 p2) (hR.E 2) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by
    simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))) (inv_inv _).le
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_1686
  obtain ⟨Γ, S1, CoreArithmeticNs2740⟩ := count_2 (CoreArithmeticNs1418.E 10 R) (fun (d : artinGaloisDef_1040 g × artinGaloisDef_1040 g ⊕ artinGaloisDef_1040 g × Fin r ⊕ Fin r × Fin r → ℤ) (γ : IsMultiplicativeSpectrumPoint (g + r)) =>
    combinatoricsGraphDef_32 γ.1 = combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 (of fun i j => d (.inl (i, j)))) ((of fun i j => d (.inr (.inl (i, j)))).map Int.cast)
      ((2 : ℚ)⁻¹ • (of fun i j => d (.inr (.inr (i, j)))).map Int.cast))
    fun d p q a b => Subtype.ext (core_arithmetic_exists_lem_626 (a.trans b.symm))
  have io := CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ
  have MatrixLinearNs1918 := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 0 R
  refine ⟨Γ, S1.trans (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 11) hR (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 11 hκ; have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 11 hr; have := CoreArithmeticNs1418.up (k := 11) (le_refl (CoreArithmeticNs1418.E 10 R)); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)), fun T hT t1 t2 matrix_linear_le_lem_2088 => ?_⟩
  obtain ⟨γ, hγ, j⟩ : ∃ γ, MatrixLinearNs1276 γ ∧ IsAbsLePred72 (arithmeticAction γ.1 T) := by
    obtain ⟨γ₀, j⟩ := G.red.1 _ hT.2
    obtain ⟨γ, hγ, c, e, hc⟩ := (sqrtNormIntegralDef g r).2.2.2 γ₀ (-(matrixMatrixDef_80 γ₀.1 * polynomial_rings_eq_lem_2610 T).map Int.floor) ((matrixLinearDef_1370 T).map re + (2 : ℝ)⁻¹ • matrixLinearDef_962
      (submoduleMatrixMatrixDef_2 ((-(matrixMatrixDef_80 γ₀.1 * polynomial_rings_eq_lem_2610 T).map Int.floor).map Int.cast)) (matrixMatrixDef_80 γ₀.1 * polynomial_rings_eq_lem_2610 T)) ((((core_arithmetic_le_lem_1308 g r).1 T hT).2.1.map _).add
      ((matrix_card_abs_le_lem_8 _ _).smul _))
    obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := polynomial_rings_mem_lem_434 f core_arithmetic_le_lem_1308 (polynomial_rings_eq_lem_670 sqrtNormIntegralDef hγ e) e hT
    refine ⟨γ, hγ, a1, a2 ▸ j, fun i k => ?_, fun i k => le_trans (le_of_eq ?_) ((hc i k).trans (by norm_num))⟩
    · rw [a3]
      generalize matrixMatrixDef_80 γ₀.1 * polynomial_rings_eq_lem_2610 T = X
      show |X i k + (((-⌊X i k⌋ : ℤ) : ℚ) : ℝ)| ≤ 1
      push_cast
      exact abs_le.2 ⟨by linarith [Int.floor_le (X i k)], by linarith [Int.lt_floor_add_one (X i k)]⟩
    · rw [polynomial_rings_le_lem_1128]
      exact congrArg abs ((add_assoc (matrixLinearDef_1370 T i k).re (c i k) _).symm.trans (add_right_comm _ _ _))
  obtain ⟨-, γ₀, b, x, -, e⟩ := (sqrtNormIntegralDef g r).2.2.1 γ hγ
  obtain ⟨-, a2, a3, polynomial_rings_le_lem_1128⟩ := polynomial_rings_mem_lem_434 f core_arithmetic_le_lem_1308 (polynomial_rings_eq_lem_670 sqrtNormIntegralDef hγ e) e hT
  obtain ⟨-, -, q, -⟩ := (f.val_fld_5668 g).1 (tau_2 T) hT.2
  have witt_subspace_eq_lem_336 := fun i k => (abs_le_lem_1718 q.posSemidef i k).trans t1
  have matrix_linear_exists_lem_470 : CombinatoricsGraphNs10 c (arithmeticAction γ₀.1 (tau_2 T)) := mvpoly_poly_eq_lem_1066 ▸ G.red.2.1 _ (a2 ▸ j.2.1)
  have mvpoly_poly_eq_lem_1986 : ∀ i k, |matrixMatrixDef_80 γ₀.1 i k| ≤ CoreArithmeticNs1418.E 8 R := fun i k => (witt_subspace_le_lem_560 (matrixMatrixDef_250 (tau_2 T)) _ (fun _ => 1) _ γ₀.1 γ₀⁻¹.1
    (2 * Fintype.card (artinGaloisDef_1040 g) + 1) (core_arithmetic_prop_lem_2660 f.val_fld_5668 hT.2 witt_subspace_eq_lem_336 p2 (CoreArithmeticNs1418.core_arithmetic_le_lem_154 2 le_rfl) (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 1) hR (by
      have := CoreArithmeticNs1418.up (k := 1) MatrixLinearNs1918; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)))
    ((f.val_fld_3972 _ Unit _ _ _ c1 (witt_subspace_eq_lem_3180 _ matrix_linear_exists_lem_470).1).1 _ (inv_pos.2 p2) (inv_le_of_inv_le₀ c1 h_le_hyp_11092)) (by positivity)
    (matrix_linear_eq_lem_11196 f.hL2 γ₀ hT.2 (witt_subspace_eq_lem_3180 _ matrix_linear_exists_lem_470).1.1) (by rw [matrix_mem_lem_2, trace_one]; linarith) i k).trans
    (CoreArithmeticNs1418.core_arithmetic_le_lem_5758 (k := 7) hR (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 h_le_hyp_1686) (by positivity) (by have := CoreArithmeticNs1418.up (k := 7) io; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  have polynomial_rings_eq_lem_4406 := abs_le_of_matrix_lem_44 mvpoly_poly_eq_lem_1986 t2
  have h_eq_hyp_3008 := le_refl (CoreArithmeticNs1418.E 8 R)
  have polynomial_rings_eq_lem_3516 : ∀ i k, |submoduleMatrixMatrixDef_2 (b.map Int.cast) i k| ≤ CoreArithmeticNs1418.E 9 R := fun i k => by
    rw [← sub_eq_of_eq_add' a3]
    exact ((abs_sub _ _).trans (add_le_add (j.2.2.1 i k) (polynomial_rings_eq_lem_4406 i k))).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 8) hR (by have := CoreArithmeticNs1418.up (k := 8) io; have := CoreArithmeticNs1418.up (k := 8) MatrixLinearNs1918; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  have complexAnalyticDef_86 := abs_le_lem_624 (g := g)
  refine ⟨γ, CoreArithmeticNs2740 (Sum.elim (fun p => γ₀.1 p.1 p.2) (Sum.elim (fun p => b p.1 p.2) fun p => x p.1 p.2)) γ ?_ e, hγ, j⟩
  rintro (p | p | ⟨i, k⟩)
  · exact CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (mvpoly_poly_eq_lem_1986 p.1 p.2)
  · exact CoreArithmeticNs1418.core_arithmetic_le_lem_6560 ((congrArg abs (Rat.cast_intCast (b p.1 p.2))).ge.trans (polynomial_rings_eq_lem_3516 p.1 p.2))
  have polynomial_rings_exists_lem_690 := (abs_sub _ _).trans (add_le_add (abs_le_of_matrix_lem_44 (abs_le_of_matrix_lem_44 (A := (matrixMatrixDef_80 γ₀.1 * polynomial_rings_eq_lem_2610 T)ᵀ) (fun i k => polynomial_rings_eq_lem_4406 k i) complexAnalyticDef_86) polynomial_rings_eq_lem_3516 i k)
    (abs_le_of_matrix_lem_44 (abs_le_of_matrix_lem_44 (A := (submoduleMatrixMatrixDef_2 (b.map Int.cast))ᵀ) (fun i k => polynomial_rings_eq_lem_3516 k i) complexAnalyticDef_86) polynomial_rings_eq_lem_4406 i k))
  have core_arithmetic_le_lem_4402 : (x i k : ℝ) = 2 * (matrixLinearDef_1370 (arithmeticAction γ.1 T) i k).re - 2 * (matrixLinearDef_1370 T i k).re - matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b.map Int.cast)) (matrixMatrixDef_80 γ₀.1 * polynomial_rings_eq_lem_2610 T) i k := by
    rw [polynomial_rings_le_lem_1128]
    generalize matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b.map Int.cast)) (matrixMatrixDef_80 γ₀.1 * polynomial_rings_eq_lem_2610 T) = y
    show _ = 2 * ((matrixLinearDef_1370 T i k).re + ((((2 : ℚ)⁻¹ * (x i k : ℚ) : ℚ) : ℝ) + 2⁻¹ * y i k)) - _ - _
    push_cast
    ring
  refine (congrArg abs core_arithmetic_le_lem_4402).trans_le (((abs_sub _ _).trans (add_le_add (b := 2 + 2 * (R : ℝ)) ?_ polynomial_rings_exists_lem_690)).trans
    (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 9) hR (by have := le_refl (CoreArithmeticNs1418.E 9 R); have := CoreArithmeticNs1418.up (k := 9) io; have := CoreArithmeticNs1418.up (k := 9) MatrixLinearNs1918; have := CoreArithmeticNs1418.up (k := 9) h_eq_hyp_3008; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)))
  have := abs_le.1 (j.2.2.2 i k)
  have := abs_le.1 (matrix_linear_le_lem_2088 i k)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end ArtinGaloisNs298.ProjectiveVarieties
