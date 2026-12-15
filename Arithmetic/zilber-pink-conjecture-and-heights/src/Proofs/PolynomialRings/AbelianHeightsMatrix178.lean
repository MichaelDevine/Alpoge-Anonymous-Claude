module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred232

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial

variable {g : ℕ}

private def matrixDef_178 {S : Type*} [Add S] (v : Fin g × Fin g → S) : Matrix (Fin g) (Fin g) S :=
  Matrix.of fun j k => v (j, k) + v (k, j)

private def matrixMatrixDef_210 {S : Type*} [CommRing S] (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (X : Matrix (Fin g) (Fin g) S) : Matrix (Fin g) (Fin g) S :=
  A.map Int.cast * X + B.map Int.cast - X * C.map Int.cast * X - X * D.map Int.cast +
    C.map Int.cast

private def matrixMatrixDef_26 {S : Type*} [CommRing S] (A C D : Matrix (Fin g) (Fin g) ℤ)
    (X : Matrix (Fin g) (Fin g) S) : Matrix (Fin g) (Fin g) S :=
  A.map Int.cast - X * C.map Int.cast - C.map Int.cast * X - D.map Int.cast

private lemma matrix_eq_lem_614 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A : Matrix (Fin g) (Fin g) ℤ) : f.mapMatrix (A.map Int.cast) = A.map Int.cast := by
  ext j k
  simp

private lemma matrix_eq_lem_2516 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A B C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) S) :
    f.mapMatrix (matrixMatrixDef_210 A B C D X) = matrixMatrixDef_210 A B C D (f.mapMatrix X) := by
  simp only [matrixMatrixDef_210, map_add, map_sub, map_mul, matrix_eq_lem_614]

private lemma matrix_eq_lem_1380 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) S) :
    f.mapMatrix (matrixMatrixDef_26 A C D X) = matrixMatrixDef_26 A C D (f.mapMatrix X) := by
  simp only [matrixMatrixDef_26, map_sub, map_mul, matrix_eq_lem_614]

private lemma matrix_eq_lem_1222 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (v : Fin g × Fin g → S) : f.mapMatrix (matrixDef_178 v) = matrixDef_178 (f ∘ v) := by
  ext j k
  simp [matrixDef_178]

private lemma polynomial_rings_eq_lem_6890 : Algebra.Transcendental ℤ ℝ := by
  rw [Algebra.transcendental_iff_not_isAlgebraic]
  intro h
  have hle := Algebra.IsAlgebraic.cardinalMk_le_max ℤ ℝ
  rw [Cardinal.mk_real, Cardinal.mk_int, max_self] at hle
  exact (not_le.mpr Cardinal.aleph0_lt_continuum) hle

private lemma polynomial_rings_prop_lem_1144 (ι : Type) [Finite ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℤ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ ℝ
  have : Algebra.Transcendental ℤ ℝ := polynomial_rings_eq_lem_6890
  have coeff_ne_zero_of_val_lem : Nonempty s := hs.nonempty_iff_transcendental.2 this
  have hcard := hs.lift_cardinalMk_eq_max_lift
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    simp only [Cardinal.lift_id, Cardinal.mk_real, Cardinal.mk_int] at hcard
    have hs0 : Cardinal.mk s ≤ Cardinal.aleph0 := (Cardinal.lt_aleph0_of_finite s).le
    have : Cardinal.continuum ≤ Cardinal.aleph0 := by
      rw [hcard]
      exact sup_le (sup_le le_rfl hs0) le_rfl
    exact (not_le.mpr Cardinal.aleph0_lt_continuum) this
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let f : ι → s := fun i => Infinite.natEmbedding s (e i)
  have hf : Function.Injective f :=
    (Infinite.natEmbedding s).injective.comp (Fin.val_injective.comp e.injective)
  exact ⟨Subtype.val ∘ f, hs.1.comp f hf⟩

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_130 {ι : Type} {x : ι → ℝ} (hx : AlgebraicIndependent ℤ x)
    {P : Matrix (Fin g) (Fin g) (MvPolynomial ι ℤ)}
    (h : (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] ℝ).toRingHom.mapMatrix P = 0) : P = 0 := by
  ext j k : 1
  have hjk := congrArg (fun M => M j k) h
  simp only [RingHom.mapMatrix_apply, map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Matrix.zero_apply] at hjk
  simpa using hx.eq_zero_of_aeval_eq_zero _ hjk

private lemma polynomial_rings_eq_zero_of_matrix_lem_6 {x : Fin g × Fin g → ℝ}
    (hx : AlgebraicIndependent ℤ x) (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (core_arithmetic_eq_of_has_deriv_lem_2 : matrixMatrixDef_210 A B C D (matrixDef_178 x) = 0) (core_arithmetic_eq_of_has_deriv_lem : matrixMatrixDef_26 A C D (matrixDef_178 x) = 0)
    (v : Fin g × Fin g → ℤ) :
    matrixMatrixDef_210 A B C D (matrixDef_178 v) = 0 ∧ matrixMatrixDef_26 A C D (matrixDef_178 v) = 0 := by
  let φ := (aeval x : MvPolynomial (Fin g × Fin g) ℤ →ₐ[ℤ] ℝ).toRingHom
  let ψ := (MvPolynomial.eval v : MvPolynomial (Fin g × Fin g) ℤ →+* ℤ)
  have hφ : φ ∘ (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ) = x := by
    funext p
    simp [φ]
  have hψ : ψ ∘ (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ) = v := by
    funext p
    simp [ψ]
  have h1 : matrixMatrixDef_210 A B C D (matrixDef_178 (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ)) = 0 :=
    polynomial_rings_eq_zero_of_mvpoly_poly_lem_130 hx (by rw [matrix_eq_lem_2516, matrix_eq_lem_1222, hφ, core_arithmetic_eq_of_has_deriv_lem_2])
  have h2 : matrixMatrixDef_26 A C D (matrixDef_178 (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ)) = 0 :=
    polynomial_rings_eq_zero_of_mvpoly_poly_lem_130 hx (by rw [matrix_eq_lem_1380, matrix_eq_lem_1222, hφ, core_arithmetic_eq_of_has_deriv_lem])
  constructor
  · have := congrArg ψ.mapMatrix h1
    rwa [matrix_eq_lem_2516, matrix_eq_lem_1222, hψ, map_zero] at this
  · have := congrArg ψ.mapMatrix h2
    rwa [matrix_eq_lem_1380, matrix_eq_lem_1222, hψ, map_zero] at this

private lemma matrix_eq_lem_830 (A : Matrix (Fin g) (Fin g) ℤ) : A.map (Int.cast : ℤ → ℤ) = A := by
  ext j k
  simp

private lemma polynomial_rings_eq_of_matrix_lem_124 (A : Matrix (Fin g) (Fin g) ℤ)
    (h : ∀ v : Fin g × Fin g → ℤ, A * matrixDef_178 v = matrixDef_178 v * A) (i j k : Fin g) :
    A j k = if j = k then A i i else 0 := by
  have hoff : ∀ a b : Fin g, a ≠ b → A a b = 0 := by
    intro a b hab
    have := congrArg (fun M => M a b) (h (Pi.single (b, b) 1))
    simp [Matrix.mul_apply, matrixDef_178, Pi.single_apply, hab, mul_add, Finset.sum_add_distrib] at this
    omega
  have hdiag : ∀ a b : Fin g, a ≠ b → A a a = A b b := by
    intro a b hab
    have := congrArg (fun M => M a b) (h (Pi.single (a, b) 1))
    simp [Matrix.mul_apply, matrixDef_178, Pi.single_apply, hab, Ne.symm hab] at this
    omega
  split_ifs with hjk
  · subst hjk
    by_cases hij : j = i
    · rw [hij]
    · exact hdiag j i hij
  · exact hoff j k hjk

private lemma polynomial_rings_eq_of_matrix_lem_118 (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (h : ∀ v : Fin g × Fin g → ℤ,
      matrixMatrixDef_210 A B C D (matrixDef_178 v) = 0 ∧ matrixMatrixDef_26 A C D (matrixDef_178 v) = 0) :
    B = 0 ∧ C = 0 ∧ D = A ∧ ∀ v : Fin g × Fin g → ℤ, A * matrixDef_178 v = matrixDef_178 v * A := by
  have witt_subspace_eq_zero_lem_174 : matrixDef_178 (0 : Fin g × Fin g → ℤ) = 0 := by
    ext j k
    simp [matrixDef_178]
  obtain ⟨h_step_hyp_4504, h_step_hyp_1968⟩ := h 0
  simp only [matrixMatrixDef_210, matrixMatrixDef_26, matrix_eq_lem_830, witt_subspace_eq_zero_lem_174, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, sub_zero] at h_step_hyp_4504 h_step_hyp_1968
  have hD : D = A := (sub_eq_zero.mp h_step_hyp_1968).symm
  have htwo : matrixDef_178 (fun p : Fin g × Fin g => if p.1 = p.2 then (1 : ℤ) else 0) =
      (2 : ℤ) • (1 : Matrix (Fin g) (Fin g) ℤ) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [matrixDef_178]
    · simp [matrixDef_178, hjk, Ne.symm hjk]
  have hC : C = 0 := by
    have core_arithmetic_eq_of_has_deriv_lem := (h fun p => if p.1 = p.2 then (1 : ℤ) else 0).2
    rw [htwo] at core_arithmetic_eq_of_has_deriv_lem
    simp only [matrixMatrixDef_26, matrix_eq_lem_830, hD, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at core_arithmetic_eq_of_has_deriv_lem
    ext j k
    have hjk := congrArg (fun M => M j k) core_arithmetic_eq_of_has_deriv_lem
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hjk
    rw [Matrix.zero_apply]
    omega
  have hB : B = 0 := by
    rw [hC, add_zero] at h_step_hyp_4504
    exact h_step_hyp_4504
  refine ⟨hB, hC, hD, fun v => ?_⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 := (h v).1
  simp only [matrixMatrixDef_210, matrix_eq_lem_830, hB, hC, hD, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    sub_zero] at core_arithmetic_eq_of_has_deriv_lem_2
  exact sub_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem_2

private def mvpolyPolyDef_30 (x : Fin g × Fin g → ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  (matrixDef_178 x).map (↑) + Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)

private lemma matrix_eq_lem_2496 (x : Fin g × Fin g → ℝ) : Siegel (mvpolyPolyDef_30 x) := by
  refine ⟨Matrix.IsSymm.ext fun j k => ?_, ?_⟩
  · by_cases hjk : j = k
    · rw [hjk]
    · simp [mvpolyPolyDef_30, matrixDef_178, hjk, Ne.symm hjk, add_comm]
  · have core_arithmetic_eq_of_has_deriv_lem : (mvpolyPolyDef_30 x).map Complex.im = 1 := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        simp [mvpolyPolyDef_30, matrixDef_178]
      · simp [mvpolyPolyDef_30, matrixDef_178, hjk]
    rw [core_arithmetic_eq_of_has_deriv_lem]
    exact Matrix.PosDef.one

private lemma polynomial_rings_eq_of_matrix_lem_76 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ≠ 0) (h : matrixMatrixDef_20 γ τ = τ) :
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      τ * matrixMatrixDef_60 γ τ := by
  unfold matrixMatrixDef_20 at h
  by_cases hd : IsUnit (matrixMatrixDef_60 γ τ).det
  · calc _ = (_ * (matrixMatrixDef_60 γ τ)⁻¹) * matrixMatrixDef_60 γ τ := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
      _ = τ * matrixMatrixDef_60 γ τ := by rw [h]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hd, Matrix.mul_zero] at h
    exact absurd h.symm hτ

private lemma polynomial_rings_eq_zero_of_matrix_lem_8 (A B C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) ℝ)
    (h : A.map (Int.cast : ℤ → ℂ) * (X.map (↑) + Complex.I • 1) + B.map Int.cast =
      (X.map (↑) + Complex.I • 1) *
        (C.map Int.cast * (X.map (↑) + Complex.I • 1) + D.map Int.cast)) :
    matrixMatrixDef_210 A B C D X = 0 ∧ matrixMatrixDef_26 A C D X = 0 := by
  let φ := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hcast : ∀ M : Matrix (Fin g) (Fin g) ℤ, M.map (Int.cast : ℤ → ℂ) = φ (M.map Int.cast) := by
    intro M
    ext j k
    simp [φ]
  have hX : X.map (↑) = φ X := rfl
  have key : φ (matrixMatrixDef_210 A B C D X) + Complex.I • φ (matrixMatrixDef_26 A C D X) = 0 := by
    rw [hcast, hcast, hcast, hcast, hX, ← sub_eq_zero] at h
    rw [← h]
    simp only [matrixMatrixDef_210, matrixMatrixDef_26, map_add, map_sub, map_mul, mul_add, add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_sub, smul_smul,
      Complex.I_mul_I, Matrix.mul_assoc]
    module
  refine ⟨?_, ?_⟩ <;> ext j k
  · have := congrArg Complex.re (congrArg (fun M => M j k) key)
    simpa [φ] using this
  · have := congrArg Complex.im (congrArg (fun M => M j k) key)
    simpa [φ] using this

theorem polynomial_rings_eq_lem_7206 : IsMatrixExistsPred218 := by
  intro g
  obtain ⟨x, hx⟩ := polynomial_rings_prop_lem_1144 (Fin g × Fin g)
  refine ⟨mvpolyPolyDef_30 x, matrix_eq_lem_2496 x, fun γ hγ hfix => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · left
    ext i
    rcases i with i | i <;> exact i.elim0
  have hτ : mvpolyPolyDef_30 x ≠ 0 := by
    intro h0
    have := congrArg (fun M => (M ⟨0, hg⟩ ⟨0, hg⟩).im) h0
    simp [mvpolyPolyDef_30] at this
  have heq := polynomial_rings_eq_of_matrix_lem_76 hτ hfix
  have h_sum_hyp_6 : ∀ M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ = M.toBlocks₁₁.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ = M.toBlocks₁₂.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ = M.toBlocks₂₁.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ = M.toBlocks₂₂.map Int.cast :=
    fun M => ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h_step_hyp_13094, h12, h21, h_step_hyp_13280⟩ := h_sum_hyp_6 γ
  unfold matrixMatrixDef_60 at heq
  rw [h_step_hyp_13094, h12, h21, h_step_hyp_13280] at heq
  obtain ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩ := polynomial_rings_eq_zero_of_matrix_lem_8 _ _ _ _ _ heq
  obtain ⟨hB, hC, hD, hcomm⟩ := polynomial_rings_eq_of_matrix_lem_118 _ _ _ _
    (polynomial_rings_eq_zero_of_matrix_lem_6 hx _ _ _ _ core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem)
  have hA : γ.toBlocks₁₁ = γ.toBlocks₁₁ ⟨0, hg⟩ ⟨0, hg⟩ • 1 := by
    ext j k
    rw [polynomial_rings_eq_of_matrix_lem_124 _ hcomm ⟨0, hg⟩ j k]
    by_cases hjk : j = k <;> simp [hjk]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, γ.toBlocks₁₁ = c • 1 := ⟨_, hA⟩
  have h_step_hyp_3590 : γ = c • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks γ]
    rw [hB, hC, hD, hc, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  rw [SymplecticGroup.mem_iff, h_step_hyp_3590, transpose_smul, transpose_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at hγ
  have hentry := congrArg (fun M => M (Sum.inl ⟨0, hg⟩) (Sum.inr ⟨0, hg⟩)) hγ
  simp only [Matrix.smul_apply, Matrix.J, fromBlocks_apply₁₂, Matrix.neg_apply,
    Matrix.one_apply_eq, smul_eq_mul] at hentry
  have hcc : c * c = 1 := by linear_combination -hentry
  rcases mul_self_eq_one_iff.mp hcc with h1 | h1
  · left
    rw [h_step_hyp_3590, h1, one_smul]
  · right
    rw [h_step_hyp_3590, h1, neg_smul, one_smul]

end Arithmetic2.AbelianHeights

