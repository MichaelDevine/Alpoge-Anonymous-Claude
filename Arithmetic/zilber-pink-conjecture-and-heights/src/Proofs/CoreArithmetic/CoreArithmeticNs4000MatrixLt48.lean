import Proofs.CombinatoricsGraph.CoreArithmeticNs4000CombinatoricsGraphEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ witt_fld : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem matrix_lt_lem_48 {X Y : Matrix ι ι ℝ} (h : matrixMatrixDef_14 X = matrixMatrixDef_14 Y) : X = Y := by
  ext i j; exact ofReal_injective (congrFun (congrFun h i) j)
theorem core_arithmetic_eq_of_matrix_lem_34 {X : ℕ → Matrix ι ι ℤ} (h : ∀ K, 0 < K → rho K (X K) = 1) : CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (X K) - 1 :=
  (witt_subspace_exists_lem_34 (B := fun _ => 1) fun K hK => matrix_zmod_iff_lem_18.2 ((h K hK).trans (map_one _).symm)).congr fun _ _ => by
    rw [← map_one polynomial_rings_eq_of_matrix_lem_166]; rfl
theorem CoreArithmeticNs3798.mvpoly_poly_eq_lem_4 {X : ℕ → Matrix ρ ρ ℂ} (h : CoreArithmeticNs3798 X) : CoreArithmeticNs3798 fun K => poly_eq_of_mvpoly_lem_166 (X K) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨poly_eq_of_mvpoly_lem_166 Z, by ext; simp [e, poly_eq_of_mvpoly_lem_166, witt_subspace_eq_lem_2366, trace, Finset.mul_sum]⟩⟩
theorem matrix_exists_lem_192 (D : SchemesCurvesNs262 Ω χ J Θ) (D' : SchemesCurvesNs262 Ω χ' J' witt_fld) (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) {π : Matrix ι ι ℂ}
    (h_step_hyp_56644 : AbelianHeightsNs314 fun _ => π) (h1 : π * π = π) (h2 : πᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω = polynomial_rings_eq_of_matrix_lem_166 Ω * π) (h3 : π * matrixMatrixDef_14 J = matrixMatrixDef_14 J * π) :
    ∃ (π' : Matrix ι ι ℂ) (A A' : Matrix ι ι ℤ) (d : ℕ), 0 < d ∧ Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω ∧ artin_galois_iff_lem_86 A * J = J * artin_galois_iff_lem_86 A ∧
      A'ᵀ * Ω * A' = ((d : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → MatrixLinearNs774 N (u N * A) (A' * u N)) ∧
      π + π - 1 = (d : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A ∧ π' + π' - 1 = (d : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A' ∧ (AbelianHeightsNs314 fun _ => π') ∧ π' * π' = π' ∧
      π'ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω = polynomial_rings_eq_of_matrix_lem_166 Ω * π' ∧ π' * matrixMatrixDef_14 J' = matrixMatrixDef_14 J' * π' ∧ (CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (u K) * π - π' * polynomial_rings_eq_of_matrix_lem_166 (u K)) ∧
      π'.trace = π.trace ∧ ∀ X : Matrix ι ι ℂ, (AbelianHeightsNs314 fun _ => X) → (CoreArithmeticNs3798 fun K => X * polynomial_rings_eq_of_matrix_lem_166 (u K)) → X = 0 := by
  have mvpoly_poly_eq_lem_1986 : AbelianHeightsNs314 fun _ : ℕ => (1 : Matrix ι ι ℂ) := by simpa using matrix_eq_lem_2286 fun _ => (1 : Matrix ι ι ℤ)
  obtain ⟨d, hd, hA⟩ := (h_step_hyp_56644.add h_step_hyp_56644).core_arithmetic_prop_lem_12 mvpoly_poly_eq_lem_1986
  obtain ⟨A, hA⟩ := hA 0
  replace hA : polynomial_rings_eq_of_matrix_lem_166 A = (d : ℂ) • (π + π - 1) := hA.symm
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have a1 : Aᵀ * Ω * A = ((d : ℤ) ^ 2) • Ω := matrix_eq_lem_1524 (by
    rw [map_mul, map_mul, matrix_eq_lem_1354, hA, matrix_eq_lem_2880]
    simp only [transpose_smul, transpose_sub, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul,
      h2, one_mul]
    simp only [mul_sub, mul_add, mul_assoc, h1, mul_one]
    push_cast; module)
  have a2 : artin_galois_iff_lem_86 A * J = J * artin_galois_iff_lem_86 A := matrix_lt_lem_48 (by
    simp only [map_mul, matrix_eq_lem_2388, hA, smul_mul_assoc, mul_smul_comm, sub_mul, add_mul, mul_sub, mul_add, h3, one_mul, mul_one])
  obtain ⟨A', a3, link, polynomial_rings_le_lem_1128⟩ := sum_eq_lem_20 D D D' D' h h hd a1 a2
  obtain ⟨w, -, hw⟩ := h.core_arithmetic_eq_lem_90 D'
  have zmodZmodDef_172 : CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (u K) * polynomial_rings_eq_of_matrix_lem_166 (w K) - 1 :=
    (core_arithmetic_eq_of_matrix_lem_34 fun K hK => (map_mul _ _ _).trans (hw K hK).2).congr fun _ _ => by rw [map_mul]
  have abs_lt_lem_228 : CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (w K) * polynomial_rings_eq_of_matrix_lem_166 (u K) - 1 :=
    (core_arithmetic_eq_of_matrix_lem_34 fun K hK => (map_mul _ _ _).trans (hw K hK).1).congr fun _ _ => by rw [map_mul]
  have can : ∀ X : Matrix ι ι ℂ, (AbelianHeightsNs314 fun _ => X) → (CoreArithmeticNs3798 fun K => X * polynomial_rings_eq_of_matrix_lem_166 (u K)) → X = 0 := fun X a b =>
    (((b.mul (matrix_eq_lem_2286 w)).core_arithmetic_prop_lem_12 (a.submodule_mem_of_ideal_lem_20 zmodZmodDef_172)).congr fun _ _ => by noncomm_ring).mvpoly_poly_eq_lem_20
  have sβ := linear_recurrence_eq_of_matrix_lem_2 hd a3
  have cβ : (d : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A' * matrixMatrixDef_14 J' = matrixMatrixDef_14 J' * (d : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A' := by
    rw [smul_mul_assoc, mul_smul_comm, ← matrix_eq_lem_2388, ← map_mul, ← map_mul, polynomial_rings_le_lem_1128]
  have h_eq_hyp_5792 := (matrix_eq_lem_2286 fun _ => A').core_arithmetic_eq_lem_300 hd
  have e₁ : CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (u K) * (π + π - 1) - (d : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A' * polynomial_rings_eq_of_matrix_lem_166 (u K) :=
    ((witt_subspace_exists_lem_34 link).core_arithmetic_eq_lem_300 hd).congr fun K _ => by
      rw [← inv_smul_smul₀ h0 (π + π - 1), ← hA, matrix_mem_lem_22, matrix_mem_lem_22, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  refine ⟨((2 : ℕ) : ℂ)⁻¹ • (1 + (d : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A'), A, A', d, hd, a1, a2, a3, link, by rw [hA, inv_smul_smul₀ h0], ?_⟩
  generalize (d : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A' = β at *
  have h_step_hyp_28872 : β * β = 1 := sub_eq_zero.1 (can _ ((h_eq_hyp_5792.mul h_eq_hyp_5792).core_arithmetic_prop_lem_12 mvpoly_poly_eq_lem_1986)
    (((h_eq_hyp_5792.submodule_mem_of_ideal_lem_20 e₁).add (e₁.mul ((h_step_hyp_56644.add h_step_hyp_56644).core_arithmetic_prop_lem_12 mvpoly_poly_eq_lem_1986))).mvpoly_poly_eq_lem_14.congr fun K _ => by
      simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h1, mul_one, one_mul]; abel))
  have h_step_hyp_20704 : βᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω = polynomial_rings_eq_of_matrix_lem_166 Ω * β := by rw [← mul_one (βᵀ * _), ← h_step_hyp_28872, ← mul_assoc, sβ]
  have h_eq_hyp_2342 := (mvpoly_poly_eq_lem_1986.add h_eq_hyp_5792).core_arithmetic_eq_lem_300 two_pos
  have e : CoreArithmeticNs3798 fun K => polynomial_rings_eq_of_matrix_lem_166 (u K) * π - ((2 : ℕ) : ℂ)⁻¹ • (1 + β) * polynomial_rings_eq_of_matrix_lem_166 (u K) := (e₁.core_arithmetic_eq_lem_300 two_pos).congr fun K _ => by
    simp only [smul_mul_assoc, mul_sub, mul_add, add_mul, mul_one, one_mul, Nat.cast_ofNat]; module
  refine ⟨by simp only [Nat.cast_ofNat]; module, h_eq_hyp_2342, ?_, ?_, ?_, e, ?_, can⟩
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, h_step_hyp_28872, Nat.cast_ofNat]; module
  · simp only [transpose_smul, transpose_add, transpose_one, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one,
      one_mul, h_step_hyp_20704]
  · simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, cβ]
  · generalize ((2 : ℕ) : ℂ)⁻¹ • (1 + β) = π' at *
    have := ((((h_step_hyp_56644.submodule_mem_of_ideal_lem_20 abs_lt_lem_228).core_arithmetic_prop_lem_12 (e.mul (matrix_eq_lem_2286 w))).core_arithmetic_prop_lem_12 (h_eq_hyp_2342.submodule_mem_of_ideal_lem_20 zmodZmodDef_172)).mvpoly_poly_eq_lem_4.congr (X' := fun _ => poly_eq_of_mvpoly_lem_166 (π' - π))
      fun K _ => by
        ext
        simp only [poly_eq_of_mvpoly_lem_166, of_apply, mul_sub, sub_mul, trace_sub, mul_one, mul_assoc, trace_mul_comm (polynomial_rings_eq_of_matrix_lem_166 (u K))]
        ring).mvpoly_poly_eq_lem_20
    exact sub_eq_zero.1 ((trace_sub _ _).symm.trans (congrFun (congrFun this ()) ()))
theorem core_arithmetic_eq_lem_1760 {R : Type} [Ring R] {p r : R} (h1 : p * p = p) (h2 : p * r * p = 0) :
    (1 - r - (1 + r) * (p + p - 1)) * ((p + p - 1) * (1 + r)) + (4 : ℕ) • ((1 - p) * r) =
      (1 - p) * ((2 : ℕ) • ((1 - r * p) * ((p + p - 1) * (1 + r))) + (4 : ℕ) • r) * (1 - p) := by
  have a1 : ∀ z, p * (p * z) = p * z := fun z => by rw [← mul_assoc, h1]
  have a2 : ∀ z, p * (r * (p * z)) = 0 := fun z => by rw [← mul_assoc, ← mul_assoc, h2, zero_mul]
  have a3 : p * (r * p) = 0 := by rw [← mul_assoc, h2]
  simp only [smul_mul_assoc, mul_smul_comm, zero_mul, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, one_mul, mul_one, h1, a1, a2, a3, mul_zero]
  abel
def matrixMatrixDef_282 {R : Type} [CommRing R] (ι : Type) [DecidableEq ι] (μ : Matrix ρ ρ R) : Matrix (ι × ρ) (ι × ρ) R :=
  Matrix.of fun p q => if p.1 = q.1 then μ q.2 p.2 else 0
omit [DecidableEq ρ] in
theorem matrix_eq_lem_2220 {R : Type} [CommRing R] (X : Matrix ι ρ R) (μ : Matrix ρ ρ R) : polynomialRingsDef_562 (X * μ) = matrixMatrixDef_282 ι μ * polynomialRingsDef_562 X := by
  ext ⟨i, j⟩ k; simp [polynomialRingsDef_562, matrixMatrixDef_282, mul_apply, Fintype.sum_prod_type, mul_comm]
theorem matrix_eq_lem_700 {R : Type} [CommRing R] (X : Matrix ι ι R) (μ : Matrix ρ ρ R) : matrixMatrixDef_282 ι μ * IsMvpolyPolyCardExistsPred10 ρ X = IsMvpolyPolyCardExistsPred10 ρ X * matrixMatrixDef_282 ι μ := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [IsMvpolyPolyCardExistsPred10, matrixMatrixDef_282, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_comm]
omit [DecidableEq ι] in
theorem matrix_eq_lem_242 {R : Type} [CommRing R] (X : Matrix ι ι R) (Y : Matrix ι ρ R) : IsMvpolyPolyCardExistsPred10 ρ X * polynomialRingsDef_562 Y = polynomialRingsDef_562 (X * Y) := by
  ext ⟨i, j⟩ k; simp [IsMvpolyPolyCardExistsPred10, polynomialRingsDef_562, mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
omit [DecidableEq ι] [DecidableEq ρ] in
theorem matrix_eq_lem_986 {R : Type} [CommRing R] (X Y : Matrix ι ρ R) : (polynomialRingsDef_562 X)ᵀ * polynomialRingsDef_562 Y = poly_eq_of_mvpoly_lem_166 (Xᵀ * Y) := by
  ext; simp [polynomialRingsDef_562, poly_eq_of_mvpoly_lem_166, mul_apply, trace, Fintype.sum_prod_type_right]
theorem matrix_exists_lem_264 (D : SchemesCurvesNs262 Ω χ J Θ) (D' : SchemesCurvesNs262 Ω χ' J' witt_fld) (S : CoreArithmeticNs1928 Ω σ Θ witt_fld u κ) (l : CombinatoricsGraphNs392 Ω σ Θ witt_fld u κ v v' s s' B C)
    (IsMatrixDetNeZeroPred8 : CoreArithmeticNs918 v) (h_step_hyp_12536 : CoreArithmeticNs918 v') {π : Matrix (ι × ρ) (ι × ρ) ℂ} (h_step_hyp_56644 : AbelianHeightsNs314 fun _ => π) (h1 : π * π = π)
    (h2 : πᵀ * IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) = IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * π) (h3 : π * IsMvpolyPolyCardExistsPred10 ρ (matrixMatrixDef_14 J) = IsMvpolyPolyCardExistsPred10 ρ (matrixMatrixDef_14 J) * π) (h4 : π * polynomialRingsDef_562 v = polynomialRingsDef_562 v) :
    ∃ (π' : Matrix (ι × ρ) (ι × ρ) ℂ) (b₀ : Matrix ι ρ ℂ), (AbelianHeightsNs314 fun _ => π') ∧ (AbelianHeightsNs314 fun _ => b₀) ∧ π' * π' = π' ∧
      π'ᵀ * IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) = IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * π' ∧ π' * IsMvpolyPolyCardExistsPred10 ρ (matrixMatrixDef_14 J') = IsMvpolyPolyCardExistsPred10 ρ (matrixMatrixDef_14 J') * π' ∧
      (CoreArithmeticNs3798 fun K => IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 (u K)) * π - π' * IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 (u K))) ∧ π'.trace = π.trace ∧ polynomialRingsDef_562 b₀ = (1 - π') * polynomialRingsDef_562 v' ∧
      (CoreArithmeticNs3798 fun K => polynomialRingsDef_562 b₀ - (1 - π') * polynomialRingsDef_562 (witt_subspace_eq_lem_2366 (B K))) ∧ ∀ μ : Matrix ρ ρ ℤ, μ.IsSymm → π * matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ) * π = 0 →
        (s * witt_subspace_eq_lem_2366 μ).trace = 0 → π' * matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ) * π' = 0 ∧
          CoreArithmeticNs3798 fun K => poly_eq_of_mvpoly_lem_166 ((s' - witt_subspace_eq_lem_2366 (C K) + b₀ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * (v' - witt_subspace_eq_lem_2366 (B K))) * witt_subspace_eq_lem_2366 μ) := by
  obtain ⟨π', A, A', d, hd, a1, a2, a3, link, hγ, hβ, h_eq_hyp_2342, p1, p2, core_arithmetic_ne_zero_lem_70, e, matrix_linear_le_lem_512, can⟩ :=
    matrix_exists_lem_192 D.pow D'.pow S.h.pow h_step_hyp_56644 h1 (by rwa [matrix_eq_lem_1378]) (by rwa [matrix_eq_lem_1800])
  simp only [matrix_eq_lem_1378, matrix_eq_lem_1800] at p2 core_arithmetic_ne_zero_lem_70 e can
  choose! k hk using fun K (hK : 0 < K) => matrix_linear_eq_lem_5910 σ hK
  have matrix_linear_eq_lem_4104 : ∀ {a b : Type}, AbelianHeightsNs314 fun _ : ℕ => (0 : Matrix a b ℂ) := ⟨1, one_pos, fun _ => ⟨0, by ext; simp [witt_subspace_eq_lem_2366]⟩⟩
  have mvpoly_poly_eq_lem_1986 : AbelianHeightsNs314 fun _ : ℕ => (1 : Matrix (ι × ρ) (ι × ρ) ℂ) := by simpa using matrix_eq_lem_2286 fun _ => (1 : Matrix (ι × ρ) _ ℤ)
  have m1 : witt_subspace_eq_lem_2366 (1 : Matrix ρ ρ ℤ) = 1 := map_one polynomial_rings_eq_of_matrix_lem_166
  have vp : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), polynomialRingsDef_562 (X * witt_subspace_eq_lem_2366 (1 + μ)) = (1 + matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ)) * polynomialRingsDef_562 X := fun X μ => by
    rw [matrix_eq_lem_1928, m1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ← matrix_eq_lem_2220]; rfl
  have polynomial_rings_eq_lem_7108 : ∀ (X : Matrix ι ρ ℂ) (μ : Matrix ρ ρ ℤ), polynomialRingsDef_562 (X * witt_subspace_eq_lem_2366 (1 - μ)) = (1 - matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ)) * polynomialRingsDef_562 X := fun X μ => by
    rw [matrix_eq_lem_290, m1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, ← matrix_eq_lem_2220]; rfl
  have tr : ∀ (X : Matrix ρ ρ ℂ) (μ : Matrix ρ ρ ℤ), μ.IsSymm → poly_eq_of_mvpoly_lem_166 ((witt_subspace_eq_lem_2366 (1 + μ))ᵀ * X * witt_subspace_eq_lem_2366 (1 + μ)) =
      poly_eq_of_mvpoly_lem_166 ((witt_subspace_eq_lem_2366 (1 - μ))ᵀ * X * witt_subspace_eq_lem_2366 (1 - μ)) + (4 : ℂ) • poly_eq_of_mvpoly_lem_166 (X * witt_subspace_eq_lem_2366 μ) := fun X μ h => by
    ext
    simp only [← core_arithmetic_lt_of_matrix_lem_4, transpose_add, transpose_sub, transpose_one, h.eq, matrix_eq_lem_1928, matrix_eq_lem_290, m1, poly_eq_of_mvpoly_lem_166, of_apply, add_mul,
      mul_add, sub_mul, mul_sub, one_mul, mul_one, trace_add, trace_sub, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      trace_mul_comm (witt_subspace_eq_lem_2366 μ) X]
    ring
  have core_arithmetic_eq_lem_13686 : ∀ {X : Matrix ι ρ ℂ} (μ : Matrix ρ ρ ℤ), CoreArithmeticNs918 X → CoreArithmeticNs918 (polynomialRingsDef_562 (X * witt_subspace_eq_lem_2366 μ)) := fun μ h p _ => by
    simp [polynomialRingsDef_562, mul_apply, witt_subspace_eq_lem_2366, h _]
  have main := fun (μ : Matrix ρ ρ ℤ) (hμ : μ.IsSymm) (h5 : π * matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ) * π = 0) (core_arithmetic_eq_lem_23628 : (s * witt_subspace_eq_lem_2366 μ).trace = 0) =>
    norm_le_lem_310 D.pow D.pow D'.pow D'.pow S.h.pow S.h.pow S.v.pow S.v.pow S.combinatorics_graph_eq_lem_6014 hd a1 a2 a3 link hγ hβ (core_arithmetic_eq_lem_13686 _ h_step_hyp_12536) (core_arithmetic_eq_lem_13686 _ IsMatrixDetNeZeroPred8)
      (core_arithmetic_eq_lem_13686 _ h_step_hyp_12536) matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104 (by
        rw [vp, polynomial_rings_eq_lem_7108, add_zero, ← h4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        congr 1
        simp only [mul_add, add_mul, sub_mul, mul_one, one_mul, h1, h5]; abel)
      (fun m => by
        rw [tr s μ hμ, show poly_eq_of_mvpoly_lem_166 (s * witt_subspace_eq_lem_2366 μ) = 0 by ext; exact core_arithmetic_eq_lem_23628]; simp) hk (l.pull (1 + μ)).pow (l.pull (1 - μ)).pow
      fun _ => rfl
  have abelianHeightsDef_526 : matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 (0 : Matrix ρ ρ ℤ)) = 0 := by ext; simp [matrixMatrixDef_282, witt_subspace_eq_lem_2366]
  have artinGaloisDef_98 : ∀ (X : Matrix ι ρ ℤ) (μ : Matrix ρ ρ ℤ), witt_subspace_eq_lem_2366 (polynomialRingsDef_562 (X * μ)) = polynomialRingsDef_562 (witt_subspace_eq_lem_2366 X * witt_subspace_eq_lem_2366 μ) := fun X μ => by rw [← matrix_mem_lem_22]; rfl
  have ε : CoreArithmeticNs3798 fun K => (1 - π') * polynomialRingsDef_562 v' - (1 - π') * polynomialRingsDef_562 (witt_subspace_eq_lem_2366 (B K)) :=
    ((main 0 isSymm_zero (by simp [abelianHeightsDef_526]) (by simp [witt_subspace_eq_lem_2366])).1.core_arithmetic_eq_lem_300 two_pos).congr fun K _ => by
      simp only [m1, Matrix.mul_one, show witt_subspace_eq_lem_2366 (polynomialRingsDef_562 (B K)) = polynomialRingsDef_562 (witt_subspace_eq_lem_2366 (B K)) from rfl, add_zero, sub_zero, Matrix.one_mul, Matrix.mul_zero, Matrix.sub_mul, Matrix.add_mul,
        Nat.cast_ofNat]
      module
  have matrix_det_ne_zero_of_lin_indep_lem_4 := core_arithmetic_eq_of_matrix_lem_526 ε ((mvpoly_poly_eq_lem_1986.core_arithmetic_prop_lem_12 h_eq_hyp_2342).mul (core_arithmetic_eq_of_matrix_lem_532 fun K => polynomialRingsDef_562 (B K)))
  obtain ⟨b₀, hb⟩ : ∃ b₀, polynomialRingsDef_562 b₀ = (1 - π') * polynomialRingsDef_562 v' := ⟨Matrix.of fun i j => ((1 - π') * polynomialRingsDef_562 v' : Matrix _ Unit ℂ) (i, j) (), rfl⟩
  refine ⟨π', b₀, h_eq_hyp_2342, (hb ▸ matrix_det_ne_zero_of_lin_indep_lem_4).matrix_linear_le_lem_2338 (fun i j => (i, j)) fun _ _ => (), p1, p2, core_arithmetic_ne_zero_lem_70, e, matrix_linear_le_lem_512, hb, hb ▸ ε,
    fun μ hμ h5 core_arithmetic_eq_lem_23628 => ?_⟩
  have h_le_hyp_9428 : AbelianHeightsNs314 fun _ : ℕ => matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ) := ⟨1, one_pos, fun _ => ⟨matrixMatrixDef_282 ι μ, by ext; simp [matrixMatrixDef_282, witt_subspace_eq_lem_2366]⟩⟩
  have q : π' * matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ) * π' = 0 := can _ ((h_eq_hyp_2342.mul h_le_hyp_9428).mul h_eq_hyp_2342)
    ((((e.mul h_le_hyp_9428).mul h_step_hyp_56644).add ((h_eq_hyp_2342.mul h_le_hyp_9428).submodule_mem_of_ideal_lem_20 e)).mvpoly_poly_eq_lem_14.congr fun K _ => by
      rw [sub_mul, sub_mul, mul_assoc _ π, mul_assoc _ _ π, h5, mul_assoc π' (IsMvpolyPolyCardExistsPred10 _ _), ← matrix_eq_lem_700]
      noncomm_ring)
  have matrixLinearDef_978 : (matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ))ᵀ * IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) = IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ) := by
    rw [← matrix_eq_lem_700]; congr 1; ext p q; simp [matrixMatrixDef_282, witt_subspace_eq_lem_2366, eq_comm, hμ.apply p.2 q.2]
  have IsCoreArithmeticLePred324 : AbelianHeightsNs314 fun _ : ℕ => IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) := by simpa only [matrix_eq_lem_1378] using matrix_eq_lem_2286 fun _ => IsMvpolyPolyCardExistsPred10 ρ Ω
  have bN := ((mvpoly_poly_eq_lem_1986.core_arithmetic_prop_lem_12 (h_le_hyp_9428.mul h_eq_hyp_2342)).mul (((h_eq_hyp_2342.add h_eq_hyp_2342).core_arithmetic_prop_lem_12 mvpoly_poly_eq_lem_1986).mul (mvpoly_poly_eq_lem_1986.add h_le_hyp_9428))).combinatorics_graph_prop_lem fun _ => 2
  have h_eq_hyp_5196 := ((main μ hμ h5 core_arithmetic_eq_lem_23628).2.core_arithmetic_eq_lem_300 two_pos).congr (X' := fun K => _) fun K _ =>
    (show ∀ X : Matrix Unit Unit ℂ, X = ((2 : ℕ) : ℂ)⁻¹ • (X + Xᵀ) from fun X => by ext; simp; ring) _
  refine ⟨q, (((((matrix_det_ne_zero_of_lin_indep_lem_4.T.mul IsCoreArithmeticLePred324).mul (bN.add (h_le_hyp_9428.combinatorics_graph_prop_lem fun _ => 4))).submodule_mem_of_ideal_lem_20 ε).core_arithmetic_prop_lem_12 h_eq_hyp_5196).core_arithmetic_eq_lem_300 four_pos).congr fun K _ => ?_⟩
  have hasDerivDef_8 : ∀ ν : Matrix ρ ρ ℤ, witt_subspace_eq_lem_2366 (poly_eq_of_mvpoly_lem_166 (νᵀ * C K * ν)) = poly_eq_of_mvpoly_lem_166 ((witt_subspace_eq_lem_2366 ν)ᵀ * witt_subspace_eq_lem_2366 (C K) * witt_subspace_eq_lem_2366 ν) := fun ν => by
    rw [← core_arithmetic_lt_of_matrix_lem_4, ← matrix_mem_lem_22, ← matrix_mem_lem_22]; ext; simp [poly_eq_of_mvpoly_lem_166, witt_subspace_eq_lem_2366, trace]
  have t1 : poly_eq_of_mvpoly_lem_166 ((s' - witt_subspace_eq_lem_2366 (C K) + b₀ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * (v' - witt_subspace_eq_lem_2366 (B K))) * witt_subspace_eq_lem_2366 μ) = poly_eq_of_mvpoly_lem_166 (s' * witt_subspace_eq_lem_2366 μ) - poly_eq_of_mvpoly_lem_166 (witt_subspace_eq_lem_2366 (C K) * witt_subspace_eq_lem_2366 μ) +
      (polynomialRingsDef_562 b₀)ᵀ * IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) * matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ) * (polynomialRingsDef_562 v' - polynomialRingsDef_562 (witt_subspace_eq_lem_2366 (B K))) := by
    rw [Matrix.mul_assoc (_ * _) (matrixMatrixDef_282 _ _), show polynomialRingsDef_562 v' - polynomialRingsDef_562 (witt_subspace_eq_lem_2366 (B K)) = polynomialRingsDef_562 (v' - witt_subspace_eq_lem_2366 (B K)) from rfl, ← matrix_eq_lem_2220,
      Matrix.mul_assoc (polynomialRingsDef_562 b₀)ᵀ, matrix_eq_lem_242, matrix_eq_lem_986]
    ext; simp [poly_eq_of_mvpoly_lem_166, add_mul, sub_mul, Matrix.mul_assoc]
  rw [t1, hb, artinGaloisDef_98, artinGaloisDef_98, vp, vp, polynomial_rings_eq_lem_7108, hasDerivDef_8, hasDerivDef_8, tr _ _ hμ, tr _ _ hμ, matrix_eq_lem_1378, ← Matrix.mul_sub, ← Matrix.mul_sub]
  have t2 := core_arithmetic_eq_lem_1760 p1 q
  generalize matrixMatrixDef_282 ι (witt_subspace_eq_lem_2366 μ) = r at *
  generalize IsMvpolyPolyCardExistsPred10 ρ (polynomial_rings_eq_of_matrix_lem_166 Ω) = O at *
  generalize polynomialRingsDef_562 v' - polynomialRingsDef_562 (witt_subspace_eq_lem_2366 (B K)) = W
  have c1 : ((1 - π') * polynomialRingsDef_562 v')ᵀ * O = (polynomialRingsDef_562 v')ᵀ * O * (1 - π') := by
    simp only [transpose_mul, transpose_sub, transpose_one, Matrix.mul_assoc, sub_mul, mul_sub, p2, one_mul, mul_one]
  have c2 : ((1 - r) * polynomialRingsDef_562 v' - (π' + π' - 1) * ((1 + r) * polynomialRingsDef_562 v'))ᵀ * O =
      (polynomialRingsDef_562 v')ᵀ * O * (1 - r - (1 + r) * (π' + π' - 1)) := by
    have h_step_hyp_8738 : ∀ z : Matrix _ (ι × ρ) ℂ, rᵀ * (O * z) = O * (r * z) := fun z => by rw [← mul_assoc, matrixLinearDef_978, mul_assoc]
    rw [← Matrix.mul_assoc (_ - 1), ← Matrix.sub_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp only [transpose_mul, transpose_sub, transpose_add, transpose_one, mul_assoc, sub_mul, mul_sub, add_mul, mul_add,
      p2, matrixLinearDef_978, h_step_hyp_8738, one_mul, mul_one]
    abel
  have matrix_linear_le_lem_2088 := congrArg (fun z => (polynomialRingsDef_562 v')ᵀ * O * z * W) t2
  rw [c1, c2]
  generalize π' + π' - 1 = β at *
  generalize 1 + r = r₁ at *
  generalize 1 - r - r₁ * β = a at *
  generalize 1 - π' = n at *
  generalize 1 - r * π' = z at *
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_zero,
    Nat.cast_ofNat, Int.cast_ofNat] at matrix_linear_le_lem_2088 ⊢
  linear_combination (norm := module) (1 / 4 : ℂ) • matrix_linear_le_lem_2088

end MatrixLinearNs2372.CoreArithmeticNs4000
