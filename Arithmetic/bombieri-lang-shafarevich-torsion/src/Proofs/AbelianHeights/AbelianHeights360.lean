import Proofs.CoreArithmetic.PMono
set_option autoImplicit false

open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.Neron CanonicalHeights.P.CoreArithmeticNs3534
open scoped ENNReal NNReal Classical

theorem CanonicalHeights.P.abelian_heights_prop_lem_360 (core_arithmetic_eq_lem_18356 : CanonicalHeights.IsAbelianHeightsLtPred12) (am : Arithmetic2.AbelianHeights.Dual.IsMatrixEqPred28) (matrix_linear_le_lem_562 : Arithmetic2.AbelianHeights.Dual.SchemesCurvesNs376) (sh : Arithmetic2.AbelianHeights.Dual.CoreArithmeticNs2770) (matrixLinearDef_216 : Arithmetic2.AbelianHeights.Dual.IsContCompactNormExistsPred) (al : Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs1014)
    (matrixLinearDef_184 : Arithmetic2.AbelianHeights.Dual.PolynomialRingsModelNs) (sl : Arithmetic2.AbelianHeights.Dual.AbelianHeightsValuesNs2) (cl : Arithmetic2.AbelianHeights.Dual.CoreArithmeticNs3562) (cp : Arithmetic2.AbelianHeights.Dual.CoreArithmeticNs152) (polynomial_rings_eq_of_matrix_lem_166 : Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs2388) (IsMatrixLinearExistsPred212 : Arithmetic2.AbelianHeights.Dual.PolynomialRingsNs572)
    (norm_sum_eq_lem_28 : Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs34) (core_arithmetic_eq_of_matrix_lem_476 : CanonicalHeights.P.CoreArithmeticNs3534.ConvexMeasureNs412) : CanonicalHeights.IsAbelianHeightsNeZeroPred32 := by
  obtain ⟨R, M₂, C₂, matrix_linear_le_lem_2338, hR⟩ := core_arithmetic_eq_of_matrix_lem_476
  intro K _ A m c s matrixLinearDef_936 H idealSubmoduleDef ω reg
  obtain ⟨MatrixLinearNs1918, MatrixLinearNs910, ConvexMeasureNs1340, h_step_hyp_31594⟩ := hR A.dim
  have abs_lt_lem_418 : ((C₂ (8 * A.dim) (R A.dim) + 1 : ℕ) : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_le.2 (matrix_linear_mem_of_mvpoly_poly_lem_134 matrixLinearDef_936 h_step_hyp_31594)
  clear h_step_hyp_31594 hR
  generalize ack 31 A.dim = B at abs_lt_lem_418 ⊢
  have nb := core_arithmetic_eq_lem_18356 _ s.e s.W s.κ s.ε s.θ s.finrankDef_12 _ H MatrixLinearNs1918 MatrixLinearNs910 idealSubmoduleDef
  letI : Algebra ArtinGaloisStruct462 ℂ := s.e.toAlgebra
  have g1 : 0 < A.dim := Nat.pos_of_ne_zero matrixLinearDef_936
  have h_step_hyp_44574 : SchemesCurvesNs270 s.X.Ω := am _ _ _ s.ε _ s.X.finrankDef_12
  have convexMeasureDef_756 : SchemesCurvesNs270 s.W := am _ _ _ s.ε _ s.finrankDef_12
  obtain ⟨n, u, n0, hu, hk⟩ := matrix_linear_le_lem_562 K s.M A s.ε _ s.X s.π s.un.abs_lt_lem_418
  obtain ⟨T, hT⟩ := sh _ s.l s.X.Ω s.W s.π.ker s.φ u.ker s.X.finrankDef_12.sg s.un.sg s.un.iso s.un.combinatorics_graph_eq_lem_462 s.wittSubspaceDef_454 hu.low hk
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, d, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, d0, core_arithmetic_le_of_matrix_zmod_lem, core_arithmetic_eq_lem_21820⟩ := norm_sum_eq_lem_28 _ n _ MatrixLinearNs1918 K A _ _ u s.W T g1 n0 MatrixLinearNs910 h_step_hyp_44574 convexMeasureDef_756 hu hT
  obtain ⟨L, _, _, b, y, F', _, _, ρ, ψ', t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, -⟩ := IsMatrixLinearExistsPred212 _ _ MatrixLinearNs1918 s.W MatrixLinearNs910 convexMeasureDef_756 Ψ x' linear_recurrence_eq_lem_320 (Nat.mul_pos (by omega) g1) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ', rfl⟩ := matrix_linear_prop_lem_1706 (Finset.mem_insert_self _ _)
  choose z hz using fun j => matrix_linear_prop_lem_1706 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ j)))
  obtain rfl : ψ' ∘ z = x₁ := funext hz
  obtain ⟨⟨m', rfl, e⟩, -⟩ := (al L _ _).2 φ' z ((matrixLinearDef_184 L _ Ψ b ψ' matrix_linear_eq_lem_12402 _ φ' z).1.2 linear_recurrence_eq_lem_844.1) fun h => linear_recurrence_eq_lem_844.2.1 (by rw [h, map_zero])
  obtain rfl : (fun j => (m'.coord j).1) = z := funext e
  have a' := (artin_galois_le_lem_16 al matrixLinearDef_184 matrix_linear_eq_lem_12402 m').2
  have r' : m'.Regular2 := fun σ => by
    obtain ⟨τ, rfl⟩ := (sl L b).2.2.1 σ
    rw [← a']
    exact linear_recurrence_eq_lem_844.2.2 τ
  have artin_galois_le_lem_2234 := (matrix_linear_le_lem_2338 _).2 _ MatrixLinearNs1918 ConvexMeasureNs1340 s.W convexMeasureDef_756.1 L _ y t1 t2 matrix_linear_le_lem_2088 F' ρ matrix_linear_lt_lem_352 m' r' (polynomial_rings_eq_of_matrix_lem_166 L _ Ψ b ψ' matrix_linear_eq_lem_12402 _ m' linear_recurrence_eq_lem_372)
  have hb := nb L _ y t1
  have h0 : 0 ≤ 2 * Height.logHeight y / Module.finrank ℚ L := div_nonneg (mul_nonneg zero_le_two (Height.logHeight_nonneg y)) (Nat.cast_nonneg _)
  obtain ⟨h_eq_hyp_3246, h_step_hyp_4392⟩ := artin_galois_le_lem_16 al matrixLinearDef_184 linear_recurrence_eq_lem_486 ω
  have n1 : ψ ω.coeff ≠ 0 := (map_ne_zero ψ).2 (coeff_eq_lem_2 ω)
  obtain ⟨f, coreArithmeticDef_570⟩ := (linear_recurrence_eq_lem_500.2.2 _ _).1 ⟨h_eq_hyp_3246, n1, fun σ => by rw [h_step_hyp_4392]; exact reg _⟩
  have artinGaloisDef_1592 := fun σ => (h_step_hyp_4392 σ).symm.trans ((linear_recurrence_eq_lem_500.2.2 _ _).2 f h_eq_hyp_3246 n1 coreArithmeticDef_570 σ)
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun h => (reg _).1.ne' ((artinGaloisDef_1592 s.e).trans (by rw [h]; simp))
  refine mono ?_ (cp K _ F _ ψ linear_recurrence_eq_lem_486 L _ Ψ b ψ' matrix_linear_eq_lem_12402 _ _ 8 ω m' (f ^ 8 * d) _ (by omega) (mul_ne_zero (pow_ne_zero _ linear_recurrence_eq_lem_96) d0) reg r'
    (polynomial_rings_eq_of_matrix_lem_166 K _ F _ ψ linear_recurrence_eq_lem_486 _ ω (cl.1 F F (AlgHom.id _ _) _ φ₀ x₀ _ _ f linear_recurrence_eq_lem_500.2.1 coreArithmeticDef_570)) (fun p => ?_) (fun σ => ?_) artin_galois_le_lem_2234)
  · push_cast at abs_lt_lem_418 ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (C₂ (8 * A.dim) (R A.dim))]
  · have e1 : artinGaloisDef_1520 p (ψ ω.coeff) (fun j => ψ (ω.coord j)) = p.v f * artinGaloisDef_1520 p φ₀ x₀ :=
      Eq.trans (by simp only [artinGaloisDef_1520, coreArithmeticDef_570]) ((matrixLinearDef_216 F F p _ φ₀ x₀).1 f linear_recurrence_eq_lem_96)
    rw [e1, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_assoc]
    exact mul_le_mul' le_rfl (core_arithmetic_le_of_matrix_zmod_lem p)
  · rw [artinGaloisDef_1592, ← a', map_mul, map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_pow, mul_assoc, pow_right_comm]
    exact mul_le_mul' le_rfl (core_arithmetic_eq_lem_21820 σ)
