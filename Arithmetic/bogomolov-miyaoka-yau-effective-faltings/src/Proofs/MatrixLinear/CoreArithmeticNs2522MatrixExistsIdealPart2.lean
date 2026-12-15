import Proofs.MatrixLinear.CoreArithmeticNs2522FinrankLe108Part2

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] {g h : ℕ}

theorem matrix_exists_of_ideal_lem {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {e : Matrix κ κ R}
    {d : R} (he : e * e = d • e) : ∃ (r : ℕ) (A : Matrix (Fin r) κ R) (B : Matrix κ (Fin r) R),
      B * A = e ∧ A * B = d • 1 ∧ ∀ m, e *ᵥ m = d • m → ∃ x, B *ᵥ x = m := by
  let S := LinearMap.eqLocus e.mulVecLin (d • LinearMap.id)
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun R κ) S
  have mem (x) : e.mulVecLin x ∈ S := show e *ᵥ e *ᵥ x = d • e *ᵥ x by
    rw [mulVec_mulVec, he, smul_mulVec]
  let a : (κ → R) →ₗ[R] (Fin r → R) := b.equivFun.toLinearMap ∘ₗ e.mulVecLin.codRestrict S mem
  let c : (Fin r → R) →ₗ[R] (κ → R) := S.subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨r, LinearMap.toMatrix' a, LinearMap.toMatrix' c, ext_iff_mulVec.2 fun x => ?_,
    ext_iff_mulVec.2 fun x => ?_,
    fun m hm => ⟨b.equivFun ⟨m, hm⟩, ?_⟩⟩
  · rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)
  · rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, smul_mulVec,
      one_mulVec]
    have : e.mulVecLin.codRestrict S mem (c x) = d • b.equivFun.symm x :=
      Subtype.ext (b.equivFun.symm x).2
    exact (congrArg b.equivFun this).trans (by rw [map_smul, LinearEquiv.apply_symm_apply])
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)

omit [DecidableEq κ] in
private theorem MatrixLinearNs2484.finrank_matrix_bij_eq_lem {P : Matrix (Fin g) κ ℂ} {j} (p : MatrixLinearNs2484 P j) :
    Fintype.card κ = g + g := by
  simpa [Module.finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective
    (P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft κ) p.2).finrank_eq

omit [DecidableEq κ] in
theorem MatrixLinearNs2484.core_arithmetic_prop_of_inj_lem {P : Matrix (Fin g) κ ℂ} {j} (p : MatrixLinearNs2484 P j) {A : Matrix ρ κ ℝ}
    {B : Matrix κ ρ ℝ}
    {M : Matrix (Fin g) (Fin h) ℂ} {Q : Matrix (Fin h) (Fin g) ℂ} (AB : A * B = 1) (h_step_hyp_48642 : Q * M = 1)
    (he : P * B.map Complex.ofReal * A.map Complex.ofReal = M * (Q * P)) :
    MatrixLinearNs2484 (Q * P * B.map Complex.ofReal) (A * j * B) ∧ B * (A * j * B) = j * B ∧
      M * (Q * P * B.map Complex.ofReal) = P * B.map Complex.ofReal := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℝ) (x : β → ℝ) :
      X.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X *ᵥ x) i : ℂ) := by
    ext; simp [mulVec, dotProduct]
  have image : M * (Q * P * B.map Complex.ofReal) = P * B.map Complex.ofReal := by
    rw [← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_240, AB, Matrix.map_one _ rfl rfl,
      Matrix.mul_one]
  have keep : B * (A * j * B) = j * B := p.witt_subspace_prop_lem_2 (by
    rw [matrix_linear_eq_of_matrix_lem_240, matrix_linear_eq_of_matrix_lem_240, matrix_linear_eq_of_matrix_lem_240, matrix_linear_eq_of_matrix_lem_240, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc P, he, p.1, Matrix.mul_assoc M, Matrix.mul_assoc Q,
        p.1, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, image])
  refine ⟨⟨?_, fun x y hxy => ?_, fun z => ?_⟩, keep, image⟩
  · rw [Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_240, keep, matrix_linear_eq_of_matrix_lem_240, ← Matrix.mul_assoc,
      Matrix.mul_assoc Q, p.1,
      Matrix.mul_smul, Matrix.smul_mul]
  · have := congrArg (M *ᵥ ·) hxy
    simp only [mulVec_mulVec, image] at this
    simp only [← mulVec_mulVec, cast] at this
    simpa [AB] using congrArg (A *ᵥ ·) (p.2.1 this)
  · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
    refine ⟨A *ᵥ y, ?_⟩
    beta_reduce at hy ⊢
    rw [← cast, mulVec_mulVec, Matrix.mul_assoc Q, Matrix.mul_assoc Q, he, ← Matrix.mul_assoc, h_step_hyp_48642,
      Matrix.one_mul,
      ← mulVec_mulVec, hy, mulVec_mulVec, h_step_hyp_48642, one_mulVec]

theorem matrix_exists_lem_50 {K : Type} [Field K] [CharZero K] (i : K →+* ℂ)
    {Ω N : Matrix (Fin g) (Fin g) ℂ}
    (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) {d : ℤ} (d₀ : d ≠ 0) {e : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
      (he : e * e = d • e)
    (hN : matrixMatrixDef_136 Ω * e.map ((↑) : ℤ → ℂ) = (d : ℂ) • (N * matrixMatrixDef_136 Ω)) :
    ∃ h ≤ g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ)
      (Φ : Matrix (Fin g ⊕ Fin g) (Fin h ⊕ Fin h) K) (Ψ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) K),
        ComplexAnalyticNs12 W ∧
      matrixMatrixDef_136 Ω * Φ.map i = M * matrixMatrixDef_136 W ∧ Φᵀ * -J (Fin g) K * Φ = -J (Fin h) K ∧
      (d : K) • (Φ * Ψ) = e.map (↑) ∧ Ψ * Φ = 1 ∧
      ∀ x (m : _ → ℤ), Φ *ᵥ x = (↑) ∘ m → ∃ m' : _ → ℤ, x = (↑) ∘ m' := by
  have scale (R : Type) [CommRing R] {α β : Type} (X : Matrix α β ℤ) :
      (d • X).map ((↑) : ℤ → R) = (d : R) • X.map (↑) := by
    ext; simp
  have h_eq_hyp_5714 (n : ℕ) : (-J (Fin n) ℤ).map ((↑) : ℤ → K) = -J (Fin n) K := by
    rw [← map_J _ (Int.castRingHom K)]; ext; simp
  have discrDef_14 : (d : ℂ) ≠ 0 := Int.cast_ne_zero.2 d₀
  have derivDef_48 : (d : ℝ) ≠ 0 := Int.cast_ne_zero.2 d₀
  have abelianHeightsDef_568 : (d : K) ≠ 0 := Int.cast_ne_zero.2 d₀
  have idem : N * N = (1 : ℂ) • N := by
    have := congrArg (· * e.map ((↑) : ℤ → ℂ)) hN
    beta_reduce at this
    rw [Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_536, he, scale, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hN,
      Matrix.mul_smul] at this
    simpa using (congrArg toCols₂ (smul_right_injective _ discrDef_14 (smul_right_injective _ discrDef_14 this))).symm
  obtain ⟨h, Q, M, MatrixLinearNs2724, h_step_hyp_48642, -⟩ := matrix_exists_of_ideal_lem idem
  obtain ⟨r, A, B, core_arithmetic_mem_lem_582, AB, combinatorics_graph_eq_lem_462⟩ := matrix_exists_of_ideal_lem he
  obtain ⟨j, p, principal⟩ := matrix_linear_exists_of_matrix_lem_58 h_step_hyp_61992
  have h_eq_hyp_764 : ((d : ℝ)⁻¹ • A.map ((↑) : ℤ → ℝ)) * B.map ((↑) : ℤ → ℝ) = 1 := by
    rw [Matrix.smul_mul, ← matrix_linear_eq_of_matrix_lem_536, AB, scale, inv_smul_smul₀ derivDef_48,
      Matrix.map_one _ Int.cast_zero Int.cast_one]
  obtain ⟨p', keep, image⟩ :=
    p.core_arithmetic_prop_of_inj_lem h_eq_hyp_764 (h_step_hyp_48642.trans (one_smul _ _)) (smul_right_injective _ discrDef_14 (by
    beta_reduce
    rw [← Matrix.mul_assoc, MatrixLinearNs2724, ← hN, ← core_arithmetic_mem_lem_582, matrix_linear_eq_of_matrix_lem_536, matrix_eq_lem_2224, ← Matrix.mul_assoc,
      ← Matrix.mul_smul]
    congr 1
    ext
    simp [discrDef_14]))
  have pos : ((((d : ℝ)⁻¹ • A.map ((↑) : ℤ → ℝ)) * j * B.map ((↑) : ℤ → ℝ))ᵀ *
      (Bᵀ * -J (Fin g) ℤ * B).map ((↑) : ℤ → ℝ)).PosDef := by
    have := principal.positive.conjTranspose_mul_mul_same (B := B.map ((↑) : ℤ →
      ℝ)) fun x y hxy => by
      simpa only [mulVec_mulVec, h_eq_hyp_764, one_mulVec] using congrArg (((d : ℝ)⁻¹ • A.map ((↑) : ℤ →
        ℝ)) *ᵥ ·) hxy
    rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← keep,
      transpose_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map, ← matrix_linear_eq_of_matrix_lem_536, ← matrix_linear_eq_of_matrix_lem_536,
      ← Matrix.mul_assoc Bᵀ] at this
  obtain ⟨W, T, C, hW, -, hP, hC⟩ := matrix_det_exists_lem_32 p' (by
    rw [transpose_mul, transpose_mul, transpose_transpose, principal.alternating, Matrix.neg_mul,
      Matrix.mul_neg,
      Matrix.mul_assoc]) pos
  have det : IsUnit ((Bᵀ * -J (Fin g) ℤ * B).map ((↑) : ℤ → K)).det := by
    have := pos.det_pos.ne'
    rw [det_mul, mul_ne_zero_iff, ← Int.cast_det, Int.cast_ne_zero] at this
    rw [← Int.cast_det]
    exact (Int.cast_ne_zero.2 this.2).isUnit
  obtain ⟨D, IsArtinGaloisEqPred1512⟩ : ∃ D : Matrix (Fin r) _ K, D * C.map ((↑) : ℤ → K) = 1 :=
    ⟨((Bᵀ * -J (Fin g) ℤ * B).map ((↑) : ℤ → K))⁻¹ * (Cᵀ * -J (Fin h) ℤ).map ((↑) : ℤ → K), by
    rw [Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_536, hC, nonsing_inv_mul _ det]⟩
  have MatrixLinearNs1104 : C.map ((↑) : ℤ → K) * D = 1 :=
    (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simpa using p'.finrank_matrix_bij_eq_lem))).1 IsArtinGaloisEqPred1512
  have back : C.map ((↑) : ℤ → K) * ((d : K)⁻¹ • A.map ((↑) : ℤ → K)) * B.map ((↑) : ℤ →
    K) = C.map (↑) := by
    rw [Matrix.mul_assoc, Matrix.smul_mul, ← matrix_linear_eq_of_matrix_lem_536, AB, scale, inv_smul_smul₀ abelianHeightsDef_568,
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
  have inv : C.map ((↑) : ℤ → K) * ((d : K)⁻¹ • A.map ((↑) : ℤ → K)) * (B.map ((↑) : ℤ →
    K) * D) = 1 := by
    rw [← Matrix.mul_assoc, back, MatrixLinearNs1104]
  refine ⟨h, ?_, W, M * T, _, _, hW, ?_, ?_, ?_, inv, fun x m hm => ?_⟩
  · simpa [h_step_hyp_48642] using (rank_mul_le_left Q M).trans (rank_le_card_width Q)
  · have cast {α : Type} (X : Matrix α (Fin r) ℤ) :
        (X.map ((↑) : ℤ → K) * D).map i = X.map ((↑) : ℤ → ℂ) * D.map i := by
      ext; simp [mul_apply]
    rw [matrix_eq_lem_2224] at image hP
    rw [cast, ← Matrix.mul_assoc, ← image, ← hP, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, ← cast, MatrixLinearNs1104,
      Matrix.map_one _ i.map_zero i.map_one, Matrix.mul_one, Matrix.mul_assoc]
  · have := congrArg (Dᵀ * ·.map ((↑) : ℤ → K) * D) hC
    simp only [matrix_linear_eq_of_matrix_lem_536, h_eq_hyp_5714, transpose_map, Matrix.mul_assoc, MatrixLinearNs1104] at this
    rw [← Matrix.mul_assoc, ← transpose_mul, MatrixLinearNs1104, transpose_one, Matrix.one_mul,
      Matrix.mul_one] at this
    simp only [this, transpose_mul, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, IsArtinGaloisEqPred1512, Matrix.one_mul, Matrix.mul_smul,
      smul_inv_smul₀ abelianHeightsDef_568,
      ← matrix_linear_eq_of_matrix_lem_536, core_arithmetic_mem_lem_582]
  · obtain ⟨y, rfl⟩ := combinatorics_graph_eq_lem_462 m ((Int.cast_injective (α := K)).comp_left (by
      beta_reduce
      rw [← matrix_linear_eq_of_matrix_lem_1070, show ((↑) : ℤ → K) ∘ (d • m) = (d : K) • ((↑) ∘ m) by
        ext; simp, ← hm,
        mulVec_mulVec, ← Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_536, ← core_arithmetic_mem_lem_582, Matrix.mul_assoc B, AB,
          Matrix.mul_smul,
        Matrix.mul_one, scale, Matrix.smul_mul, smul_mulVec]))
    refine ⟨C *ᵥ y, ?_⟩
    rw [← one_mulVec x, ← inv, ← mulVec_mulVec, hm, ← matrix_linear_eq_of_matrix_lem_1070, mulVec_mulVec,
      back,
      matrix_linear_eq_of_matrix_lem_1070]

end CoreArithmeticNs2522
