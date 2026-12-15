import Proofs.MatrixLinear.MatrixLinearNs1720ArtinGaloisNs846
import Proofs.MatrixLinear.LCoreArithmeticNs1650

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1090.C
open Matrix PureShimura.L PureShimura.R PureShimura.E.MatrixLinearNs1720
open MatrixLinearNs2372 (matrixMatrixDef_80 ConvexMeasureNs1494)
open scoped Kronecker
variable {n : ℕ} {L L' : MatrixMatrixSumStruct n}

section
variable {R : Type} [CommRing R] {g g' : CoreArithmeticNs1920 n R}
variable (L L') in
def PolynomialRingsNs38 (g : CoreArithmeticNs1920 n R) : Prop := ∀ x, g * ad L R x = ad L' R (g *ᵥ x) * g
theorem matrix_iff_lem_138 (g : CoreArithmeticNs1920 n R) (i k j) : (ad L R (g *ᵥ Pi.single i 1) * g) k j = (MatrixLinearNs540 L R * (g ⊗ₖ g)) k (i, j) := by
  simp [ad, MatrixLinearNs540, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
theorem matrix_linear_iff_lem_224 : PolynomialRingsNs38 L L' g ↔ g * MatrixLinearNs540 L R = MatrixLinearNs540 L' R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * MatrixLinearNs540 L R) k (i, j) := fun i k j => by
    simp [ad, MatrixLinearNs540, mul_apply, Pi.single_apply]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, matrix_iff_lem_138], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, matrix_iff_lem_138])
theorem PolynomialRingsNs38.matrix_linear_eq_lem_11628 (h : PolynomialRingsNs38 L L' g) (e : g * g' = 1) (x : IsPolynomialRingsEqPred490 n R) : ad L' R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem PolynomialRingsNs38.matrix_linear_mem_lem_2370 (h : PolynomialRingsNs38 L L' g) (e : g * g' = 1) : gᵀ * matrix_linear_mem_lem_2370 L' R * g = matrix_linear_mem_lem_2370 L R := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, h.matrix_linear_eq_lem_11628 e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem det_mem_lem_32 {S : Subring R} (h : ArtinGaloisNs846 S g) : g.det ∈ S := by
  rw [det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)
end
theorem PolynomialRingsNs38.matrix_linear_nonempty_lem_12 {g g' : CoreArithmeticNs1920 n ℝ} (a : PolynomialRingsNs38 L L' g) (e : g * g' = 1) {y : IsPolynomialRingsEqPred490 n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) : g *ᵥ y ∈ matrix_linear_nonempty_lem_12 L' := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.matrix_linear_eq_lem_11628 e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(PureShimura.matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y) * g').PosDef at this
    change (-(PureShimura.matrix_linear_mem_lem_2370 L' ℝ * matrixDef_210 L' (g *ᵥ y))).PosDef
    have t : matrixDef_210 L' (g *ᵥ y) = g * matrixDef_210 L y * g' := by
      simp only [matrixDef_210, a.matrix_linear_eq_lem_11628 e, two_smul]
      linear_combination (norm := noncomm_ring) 2 * (g * ad L ℝ y * e' * ad L ℝ y * g') - e
    convert this using 1
    rw [t, ← a.matrix_linear_mem_lem_2370 e]
    simp only [mul_neg, neg_mul, ← mul_assoc]
    rw [← transpose_mul, e, transpose_one, one_mul]
theorem PolynomialRingsNs38.linear_recurrence_eq_of_computable_lem {α α' : CoreArithmeticNs1920 n ℚ} (a : PolynomialRingsNs38 L L' α) (e : α * α' = 1) : PolynomialRingsNs38 L L' (submoduleMatrixMatrixDef_2 α) ∧ submoduleMatrixMatrixDef_2 α * submoduleMatrixMatrixDef_2 α' = 1 :=
  ⟨matrix_linear_iff_lem_224.2 (by ext k p; simpa [mul_apply, MatrixLinearNs540, submoduleMatrixMatrixDef_2] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ (matrix_linear_iff_lem_224.1 a) k p)),
    (map_mul (coeff_deg_sum_mem_lem ℝ) α α').symm.trans (by rw [e, map_one])⟩
theorem PolynomialRingsNs38.prime_spectrum_ideal_norm_ideal_le_lem_2 {α α' : CoreArithmeticNs1920 n ℚ} (a : PolynomialRingsNs38 L L' α) (e : α * α' = 1) {J J'} (h : J ∈ PureShimura.matrix_linear_nonempty_lem_12 L) (h' : J' ∈ PureShimura.matrix_linear_nonempty_lem_12 L') (p : submoduleMatrixMatrixDef_2 α *ᵥ J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' J') :
    PolynomialRingsNs280.MatrixLinearNs62 ⟨n, L, J, h⟩ ⟨n, L', J', h'⟩ α := by
  refine ⟨(rank_of_isUnit α (IsUnit.of_mul_eq_one _ e)).trans (Fintype.card_fin n), rfl, a, fun x hx => ?_⟩
  change submoduleMatrixMatrixDef_2 α *ᵥ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L' J'
  rw [matrix_linear_prop_of_mvpoly_poly_lem_2, connectedComponentIn_eq p]
  have s : (submoduleMatrixMatrixDef_2 α).mulVec '' PureShimura.matrix_linear_nonempty_lem_12 L ⊆ PureShimura.matrix_linear_nonempty_lem_12 L' := by rintro _ ⟨v, m, rfl⟩; exact (a.linear_recurrence_eq_of_computable_lem e).1.matrix_linear_nonempty_lem_12 (a.linear_recurrence_eq_of_computable_lem e).2 m
  exact connectedComponentIn_mono _ s (ContinuousOn.image_connectedComponentIn_subset (f := (submoduleMatrixMatrixDef_2 α).mulVec)
    (submoduleMatrixMatrixDef_2 α).mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)

theorem matrixLinearDef_438 {e e' : CoreArithmeticNs1920 n ℚ} (i : e * e' = 1) {β : Matrix (Fin n) (Fin n × Fin n) ℤ}
    (h : ∀ k p, (β k p : ℚ) = (e' * MatrixLinearNs540 L ℚ * (e ⊗ₖ e)) k p) : ∃ L', MatrixLinearNs540 L' ℤ = β ∧ PolynomialRingsNs38 L L' e' := by
  obtain ⟨c, hc⟩ : ∃ c : Fin n → CoreArithmeticNs1920 n ℤ, ∀ i k j, c i k j = β k (i, j) := ⟨fun i => of fun k j => β k (i, j), fun _ _ _ => rfl⟩
  have c2 : ∀ i, (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ Pi.single i 1) * e) := fun i => Matrix.ext fun k j => by
    rw [map_apply, hc, h, Matrix.mul_assoc, mul_apply, mul_apply]
    simp only [matrix_iff_lem_138]
  have matrix_linear_le_lem_2338 : ∀ x : IsPolynomialRingsEqPred490 n ℚ, ∑ i, x i • (c i).map (Int.cast : ℤ → ℚ) = e' * (ad L ℚ (e *ᵥ x) * e) := fun x => by
    rw [congrArg e.mulVec (pi_eq_sum_univ' x)]
    simp only [matrix_linear_eq_lem_13338, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, (fun a => (c i a j : ℚ)) = e' *ᵥ ad L ℚ (e *ᵥ Pi.single i 1) *ᵥ e *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← c2, mulVec_single_one]; rfl
  have k : ∀ X, e * (e' * X) = X := fun X => by rw [← mul_assoc, i, one_mul]
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩, Matrix.ext fun k p => hc _ _ _, fun x => ?_⟩
  · have := hw i j
    rw [matrix_eq_lem_1910, mulVec_neg, ← hw] at this
    exact_mod_cast show (c i a j : ℚ) = -(c j a i : ℚ) from congrFun this a
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → ℚ) = ∑ a, (c i a j : ℚ) • (c a).map (Int.cast : ℤ → ℚ) :=
      Matrix.ext fun p q => by simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → ℚ) = (c i).map (Int.cast : ℤ → ℚ) * (c j).map (Int.cast : ℤ → ℚ) -
        (c j).map (Int.cast : ℤ → ℚ) * (c i).map (Int.cast : ℤ → ℚ) := Matrix.ext fun p q => by simp [mul_apply]
    refine t.trans (Eq.trans ?_ (s.trans (matrix_linear_le_lem_2338 _)).symm)
    rw [hw, mulVec_mulVec _ e, ‹e * e' = 1›, one_mulVec, matrix_linear_eq_lem_4996, c2, c2]
    simp only [mul_sub, sub_mul, mul_assoc, k]
  · refine Eq.trans ?_ (congrArg (· * e') (matrix_linear_le_lem_2338 _)).symm
    rw [mulVec_mulVec, i, one_mulVec, mul_assoc, mul_assoc, i, mul_one]

theorem matrix_linear_eq_of_matrix_det_lem_10 (h : (matrix_linear_mem_lem_2370 L ℝ).det ≠ 0) {K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {d : ℝ} (hK : (matrix_linear_mem_lem_2370 L ℝ ⊗ₖ matrix_linear_mem_lem_2370 L ℝ) * K = d • 1) :
    (fromBlocks 0 (-(K * (MatrixLinearNs540 L ℝ)ᵀ * matrix_linear_mem_lem_2370 L ℝ)) (d • MatrixLinearNs540 L ℝ) 0 * fromBlocks 0 (-(K * (MatrixLinearNs540 L ℝ)ᵀ * matrix_linear_mem_lem_2370 L ℝ)) (d • MatrixLinearNs540 L ℝ) 0).trace =
      2 * d ^ 2 * n := by
  obtain ⟨M, m⟩ : ∃ M, M * matrix_linear_mem_lem_2370 L ℝ = 1 := ⟨_, nonsing_inv_mul _ h.isUnit⟩
  obtain rfl : K = d • (M ⊗ₖ M) := by
    rw [← Matrix.one_mul K, ← one_kronecker_one, ← m, mul_kronecker_mul, Matrix.mul_assoc, hK, Matrix.mul_smul, Matrix.mul_one]
  have g : ∀ i j i' j', ((MatrixLinearNs540 L ℝ)ᵀ * matrix_linear_mem_lem_2370 L ℝ * MatrixLinearNs540 L ℝ) (i, j) (i', j') =
      -(matrix_linear_mem_lem_2370 L ℝ * (ad L ℝ (Pi.single i 1) * ad L ℝ (Pi.single i' 1))) j j' := fun i j i' j' => by
    rw [← mul_assoc, ← Matrix.neg_apply, ← neg_mul, ← eq_neg_of_add_eq_zero_left (matrix_eq_zero_lem_202 _)]
    simp [ad, MatrixLinearNs540, mul_apply, Pi.single_apply]
  have g2 : ∀ i i', ∑ j', ∑ j, M j' j * ((MatrixLinearNs540 L ℝ)ᵀ * matrix_linear_mem_lem_2370 L ℝ * MatrixLinearNs540 L ℝ) (i, j) (i', j') = -matrix_linear_mem_lem_2370 L ℝ i i' := fun i i' => by
    have := matrix_linear_eq_lem_12614 (L := L) (R := ℝ) (Pi.single i 1) (Pi.single i' 1)
    rw [single_dotProduct, one_mul, mulVec_single_one, ← Matrix.one_mul (_ * _), ← m, Matrix.mul_assoc] at this
    simp only [g, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg this.symm
  have t : ((M ⊗ₖ M) * ((MatrixLinearNs540 L ℝ)ᵀ * matrix_linear_mem_lem_2370 L ℝ * MatrixLinearNs540 L ℝ)).trace = -n := by
    generalize (MatrixLinearNs540 L ℝ)ᵀ * matrix_linear_mem_lem_2370 L ℝ * MatrixLinearNs540 L ℝ = G at g2
    have := congrArg trace m
    rw [trace_one, Fintype.card_fin] at this
    rw [← this]
    simp only [trace, diag, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, mul_assoc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [← Finset.mul_sum, g2, mul_neg]
  have tb : ∀ (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (B : CoreArithmeticNs1920 n ℝ), (fromBlocks A 0 0 B).trace = A.trace + B.trace := fun A B => by
    simp [trace]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, tb]
  rw [trace_mul_comm (d • MatrixLinearNs540 L ℝ)]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, trace_neg, trace_smul, Matrix.mul_assoc, smul_eq_mul] at t ⊢
  rw [t]; ring

theorem det_abs_le_lem_8 (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) (n : ℕ) (Δ : ℤ) {c : ℝ} (hc : 0 < c) : ∃ N : ℕ, ∀ D : PolynomialRingsNs280, D.n = n → (matrix_linear_mem_lem_2370 D.L ℤ).det = Δ →
    ∀ P y, D.PolynomialRingsNs6 P c y → ∀ i j, |(P⁻¹.1 * MatrixLinearNs540 D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := polynomialRingsDef_692 witt_subspace_le_lem_560 ((Fin n × Fin n) ⊕ Fin n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|2 * ((Δ ^ n * Δ ^ n : ℤ) : ℝ) ^ 2 * n| + 1))
  refine ⟨N, ?_⟩
  rintro D rfl rfl P y ⟨hy, χ, w⟩ i j
  have tensorKronecker : matrixMatrixDef_80 (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℝ := by ext; simp [matrixMatrixDef_80, matrix_linear_mem_lem_2370]
  have IsCoreArithmeticLePred110 : ∀ A : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_80 (A ⊗ₖ A) = matrixMatrixDef_80 A ⊗ₖ matrixMatrixDef_80 A := fun A => by ext; simp [matrixMatrixDef_80]
  obtain ⟨d, K', d1, d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d = (matrix_linear_mem_lem_2370 D.L ℤ).det ^ D.n * (matrix_linear_mem_lem_2370 D.L ℤ).det ^ D.n ∧ d ≠ 0 ∧
      (matrix_linear_mem_lem_2370 D.L ℝ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℝ) * matrixMatrixDef_80 K' = (d : ℝ) • 1 :=
    ⟨(matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ).det, adjugate (matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ), by rw [det_kronecker, Fintype.card_fin], by
      have : (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := fun e => det_ne_zero_lem_14 (R := ℝ) D.mem (by rw [← tensorKronecker, matrixMatrixDef_80, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← tensorKronecker, ← IsCoreArithmeticLePred110, ← matrix_det_abs_exists_lem, mul_adjugate]
      generalize (matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ).det = e
      ext a b; simp only [matrixMatrixDef_80, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (MatrixLinearNs540 D.L ℤ)ᵀ * matrix_linear_mem_lem_2370 D.L ℤ)) (d • MatrixLinearNs540 D.L ℤ) 0 := ⟨_, rfl⟩
  have eA : matrixMatrixDef_80 A = fromBlocks 0 (-(matrixMatrixDef_80 K' * (MatrixLinearNs540 D.L ℝ)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ)) ((d : ℝ) • MatrixLinearNs540 D.L ℝ) 0 := by
    rw [hA, ← tensorKronecker]; ext (a | a) (b | b) <;> simp [matrixMatrixDef_80, MatrixLinearNs540, mul_apply, -zsmul_eq_mul]
  rw [← d1, ← matrix_linear_eq_of_matrix_det_lem_10 (det_ne_zero_lem_14 D.mem) hK, ← eA] at hN
  have p := WittSubspaceNs26.matrix_mem_lem_114 hy
  have complexAnalyticDef_38 := ((witt_subspace_eq_lem_2272 _ _ c _ χ hc w).2 _ χ w).1
  have complexAnalyticDef_128 := ((witt_subspace_eq_lem_2272 _ _ _ _ _ m0 ((witt_subspace_eq_lem_2272 _ Unit _ _ _ (pow_pos hc 2) complexAnalyticDef_38).1 _ m0 (min_le_right _ _))).2 _ χ
    ((witt_subspace_eq_lem_2272 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.exp_norm_exists_lem_6 y = -((matrixDef_210 D.L y)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) := by rw [idealDef_134 p]; rfl
  have IsMatrixSumEqPred2 : (D.exp_norm_exists_lem_6 y)ᵀ = D.exp_norm_exists_lem_6 y := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).1
  have a1 : ((d : ℝ) • MatrixLinearNs540 D.L ℝ)ᵀ * D.exp_norm_exists_lem_6 y = (D.exp_norm_exists_lem_6 y ⊗ₖ D.exp_norm_exists_lem_6 y) * -(matrixMatrixDef_80 K' * (MatrixLinearNs540 D.L ℝ)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) := by
    rw [q, show ∀ X : CoreArithmeticNs1920 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrixMatrixDef_80 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (MatrixLinearNs540 D.L ℝ), ← matrix_iff_lem_24.1 (matrix_linear_eq_lem_8440 p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (H (fromBlocks (D.exp_norm_exists_lem_6 y ⊗ₖ D.exp_norm_exists_lem_6 y) 0 0 (D.exp_norm_exists_lem_6 y)) A (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ _ (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show matrixMatrixDef_80 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (matrixMatrixDef_80 P.1 ⊗ₖ matrixMatrixDef_80 P.1) 0 0 (matrixMatrixDef_80 P.1) by
        ext (a | a) (b | b) <;> simp [matrixMatrixDef_80]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, matrixMatrixDef_80] using complexAnalyticDef_128) (by
      have := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, IsMatrixSumEqPred2, transpose_transpose] at a2
      rw [eA]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this


theorem artinGaloisDef_318 (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) (n : ℕ) (Δ : ℤ) : ∃ 𝒟 : Set (MatrixMatrixSumStruct n × IsPolynomialRingsEqPred490 n ℝ), 𝒟.Finite ∧
    ∀ (L : MatrixMatrixSumStruct n) J (h : J ∈ matrix_linear_nonempty_lem_12 L), (matrix_linear_mem_lem_2370 L ℤ).det = Δ →
      ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ matrix_linear_nonempty_lem_12 p.1) (κ : matrixLinearDef_768 n), PolynomialRingsNs280.MatrixLinearNs62 ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (submoduleDef_162 κ) := by
  obtain ⟨c, hc, H⟩ := core_arithmetic_exists_lem_600 matrix_linear_exists_lem_470 sqrtNormIntegralDef n
  obtain ⟨N, hN⟩ := det_abs_le_lem_8 witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 n Δ hc
  choose! y hy using fun (L : MatrixMatrixSumStruct n) (h : (matrix_linear_nonempty_lem_12 L).Nonempty) => h
  have f : {L : MatrixMatrixSumStruct n | (matrix_linear_nonempty_lem_12 L).Nonempty ∧ ∀ i j, |MatrixLinearNs540 L ℤ i j| ≤ N}.Finite := Set.Finite.of_finite_image (f := fun L => MatrixLinearNs540 L ℤ)
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset
      (Set.image_subset_iff.2 fun L u i j => abs_le.1 (u.2 i j))) (by
      rintro ⟨c, _, _⟩ - ⟨c', _, _⟩ - e
      obtain rfl : c = c' := funext fun i => Matrix.ext fun k j => congrFun₂ e k (i, j)
      rfl)
  refine ⟨_, f.biUnion fun L u => (matrix_linear_eventually_of_mvpoly_poly_lem (hy L u.1)).image (Prod.mk L), fun L J h d => ?_⟩
  have m : J ∈ PolynomialRingsNs280.X ⟨n, L, J, h⟩ := mem_connectedComponentIn h
  obtain ⟨P, χ, w⟩ := H _ (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 m)
  obtain ⟨L', e, a⟩ := matrixLinearDef_438 (L := L) (matrix_linear_eq_lem_8980 (R := ℚ) P).1 (β := P⁻¹.1 * MatrixLinearNs540 L ℤ * (P.1 ⊗ₖ P.1)) fun k p => by
    simp only [mul_apply, MatrixLinearNs540, of_apply, map_apply, kroneckerMap_apply, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have i := (matrix_linear_eq_lem_8980 (R := ℚ) P).2
  have p := (a.linear_recurrence_eq_of_computable_lem i).1.matrix_linear_nonempty_lem_12 (a.linear_recurrence_eq_of_computable_lem i).2 h
  obtain ⟨Y, -, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := matrix_linear_le_lem_378 (hy L' ⟨_, p⟩) p
  exact ⟨(L', z), Set.mem_biUnion (x := L') ⟨⟨_, p⟩, e ▸ hN ⟨n, L, J, h⟩ rfl d P J ⟨m, χ, w⟩⟩ ⟨z, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, rfl⟩, matrix_linear_mem_lem_1776, P⁻¹,
    a.prime_spectrum_ideal_norm_ideal_le_lem_2 i h matrix_linear_mem_lem_1776 (matrix_linear_mem_lem_616 ▸ cont_mem_lem_18 Y (mem_connectedComponentIn matrix_linear_mem_lem_1776))⟩

theorem det_norm_exists_of_prime_lem (ℓ : ℕ) [Fact ℓ.Prime] {J₀} (h₀ : J₀ ∈ matrix_linear_nonempty_lem_12 L) (g : CoreArithmeticNs1920 n ℚ_[ℓ]) (u : IsUnit g) (a : MatrixLinearNs2814 L g) : ∃ (L' : MatrixMatrixSumStruct n) (J : IsPolynomialRingsEqPred490 n ℝ)
    (h : J ∈ matrix_linear_nonempty_lem_12 L') (e : ℕ) (A A' : CoreArithmeticNs1920 n ℤ) (α : CoreArithmeticNs1920 n ℚ), PolynomialRingsNs280.MatrixLinearNs62 ⟨n, L, J₀, h₀⟩ ⟨n, L', J, h⟩ α ∧ (matrix_linear_mem_lem_2370 L' ℤ).det = (matrix_linear_mem_lem_2370 L ℤ).det ∧
      A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
      (∀ i k, ‖(α.map Rat.cast * g⁻¹ : CoreArithmeticNs1920 n ℚ_[ℓ]) i k‖ ≤ 1) ∧ ∀ i k, ‖(g * α⁻¹.map Rat.cast : CoreArithmeticNs1920 n ℚ_[ℓ]) i k‖ ≤ 1 := by
  have i := mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u)
  obtain ⟨e, e', j, s, s', b, b'⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem i
  replace b := norm_iff_lem_80.1 b
  replace b' := norm_iff_lem_80.1 b'
  have j' := mul_eq_one_comm.1 j
  choose β hβ using fun k p => matrix_linear_eq_of_norm_lem_16 (abs_mem_lem_362 (L := L) (T := 0) s s' (.inl (k, p))) (by
    have := abs_mem_lem_362 (L := L) (T := 0) b b' (.inl (k, p))
    rwa [matrix_linear_eq_lem_7294 a (mul_eq_one_comm.1 i) (by ext; simp [mulVec, dotProduct]), ← matrix_abs_lt_lem_20] at this)
  obtain ⟨L', -, a'⟩ := matrixLinearDef_438 (L := L) j (β := of β) fun k p => (hβ k p).symm
  have p := (a'.linear_recurrence_eq_of_computable_lem j').1.matrix_linear_nonempty_lem_12 (a'.linear_recurrence_eq_of_computable_lem j').2 h₀
  have dg : ‖g.det‖ = 1 := by
    have := congrArg det (a.matrix_linear_mem_lem_2370 i)
    rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (det_ne_zero_lem_14 h₀)] at this
    rcases mul_self_eq_one_iff.1 this with v | v <;> simp [v]
  have dq : ∀ X : CoreArithmeticNs1920 n ℚ, (coeff_deg_sum_mem_lem ℚ_[ℓ] X).det = (X.det : ℚ) := fun X => ((Rat.castHom ℚ_[ℓ]).map_det X).symm
  obtain ⟨z, hz⟩ := matrix_linear_eq_of_norm_lem_16 (det_mem_lem_32 s) (by
    have : ‖_‖ ≤ 1 := det_mem_lem_32 b
    rwa [det_mul, norm_mul, dg, one_mul, dq] at this)
  obtain ⟨z', hz'⟩ := matrix_linear_eq_of_norm_lem_16 (det_mem_lem_32 s') (by
    have : ‖_‖ ≤ 1 := det_mem_lem_32 b'
    rwa [det_mul, norm_mul, det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, dg, inv_one, mul_one, dq] at this)
  have ex : ∀ X : CoreArithmeticNs1920 n ℚ, ArtinGaloisNs846 (PolynomialRingsNs1146 ℓ) X → ∀ᶠ m : ℕ in Filter.atTop, ∃ A : CoreArithmeticNs1920 n ℤ, A.map (Int.cast : ℤ → ℚ) = (ℓ ^ m : ℚ) • X := fun X h => by
    choose k w hw using h
    filter_upwards [Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => Filter.eventually_ge_atTop (k p q)] with m hm
    refine ⟨of fun p q => ℓ ^ (m - k p q) * w p q, Matrix.ext fun p q => ?_⟩
    rw [map_apply, of_apply, Int.cast_mul, ← hw, Int.cast_pow, Int.cast_natCast, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hm p q)]
    rfl
  obtain ⟨m, ⟨A, hA⟩, A', hA'⟩ := ((ex e' s').and (ex e s)).exists
  refine ⟨L', _, p, m, A, A', e', a'.prime_spectrum_ideal_norm_ideal_le_lem_2 j' h₀ p (mem_connectedComponentIn p), ?_, hA, ?_⟩
  · have k : ∀ L : MatrixMatrixSumStruct n, (matrix_linear_mem_lem_2370 L ℚ).det = (matrix_linear_mem_lem_2370 L ℤ).det := fun L => by rw [Int.cast_det]; rfl
    have t := congrArg det (a'.matrix_linear_mem_lem_2370 j')
    have t' := congrArg det j
    rw [det_mul, hz, hz', det_one] at t'
    rw [det_mul, det_mul, det_transpose, hz', k, k] at t
    norm_cast at t t'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' t' with v | v <;> simpa [v.2]       using t
  · rw [inv_eq_left_inv j]
    exact ⟨hA', b', b⟩
end PureShimura.MatrixLinearNs1090.C
