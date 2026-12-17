module
public import Proofs.Matrix.MatrixComplexDeriv15

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial

variable {g : ℕ}

private def matrixDef_63 {S : Type*} [Add S] (v : Fin g × Fin g → S) : Matrix (Fin g) (Fin g) S :=
  Matrix.of fun j k => v (j, k) + v (k, j)

private def matrixDef_242 {S : Type*} [CommRing S] (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (X : Matrix (Fin g) (Fin g) S) : Matrix (Fin g) (Fin g) S :=
  A.map Int.cast * X + B.map Int.cast - X * C.map Int.cast * X - X * D.map Int.cast +
    C.map Int.cast

private def matrixDef_13 {S : Type*} [CommRing S] (A C D : Matrix (Fin g) (Fin g) ℤ)
    (X : Matrix (Fin g) (Fin g) S) : Matrix (Fin g) (Fin g) S :=
  A.map Int.cast - X * C.map Int.cast - C.map Int.cast * X - D.map Int.cast

private lemma eq_of_matrix_ring_hom_lem_11 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A : Matrix (Fin g) (Fin g) ℤ) : f.mapMatrix (A.map Int.cast) = A.map Int.cast := by
  ext j k
  simp

private lemma eq_of_matrix_ring_hom_lem_34 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A B C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) S) :
    f.mapMatrix (matrixDef_242 A B C D X) = matrixDef_242 A B C D (f.mapMatrix X) := by
  simp only [matrixDef_242, map_add, map_sub, map_mul, eq_of_matrix_ring_hom_lem_11]

private lemma eq_of_matrix_ring_hom_lem_21 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (A C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) S) :
    f.mapMatrix (matrixDef_13 A C D X) = matrixDef_13 A C D (f.mapMatrix X) := by
  simp only [matrixDef_13, map_sub, map_mul, eq_of_matrix_ring_hom_lem_11]

private lemma eq_of_ring_hom_lem_189 {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (v : Fin g × Fin g → S) : f.mapMatrix (matrixDef_63 v) = matrixDef_63 (f ∘ v) := by
  ext j k
  simp [matrixDef_63]

private lemma aux_lem_30956 : Algebra.Transcendental ℤ ℝ := by
  rw [Algebra.transcendental_iff_not_isAlgebraic]
  intro h
  have hle := Algebra.IsAlgebraic.cardinalMk_le_max ℤ ℝ
  rw [Cardinal.mk_real, Cardinal.mk_int, max_self] at hle
  exact (not_le.mpr Cardinal.aleph0_lt_continuum) hle

private lemma aux_exists_lem_320 (ι : Type) [Finite ι] :
    ∃ x : ι → ℝ, AlgebraicIndependent ℤ x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ ℝ
  have : Algebra.Transcendental ℤ ℝ := aux_lem_30956
  have aux_sym_8036 : Nonempty s := hs.nonempty_iff_transcendental.2 this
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

private lemma eq_zero_of_mvpoly_matrix_lem_6 {ι : Type} {x : ι → ℝ} (hx : AlgebraicIndependent ℤ x)
    {P : Matrix (Fin g) (Fin g) (MvPolynomial ι ℤ)}
    (h : (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] ℝ).toRingHom.mapMatrix P = 0) : P = 0 := by
  ext j k : 1
  have hjk := congrArg (fun M => M j k) h
  simp only [RingHom.mapMatrix_apply, map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Matrix.zero_apply] at hjk
  simpa using hx.eq_zero_of_aeval_eq_zero _ hjk

private lemma eq_zero_of_matrix_lem_24 {x : Fin g × Fin g → ℝ}
    (hx : AlgebraicIndependent ℤ x) (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (aux_sym_8919 : matrixDef_242 A B C D (matrixDef_63 x) = 0) (aux_sym_6739 : matrixDef_13 A C D (matrixDef_63 x) = 0)
    (v : Fin g × Fin g → ℤ) :
    matrixDef_242 A B C D (matrixDef_63 v) = 0 ∧ matrixDef_13 A C D (matrixDef_63 v) = 0 := by
  let φ := (aeval x : MvPolynomial (Fin g × Fin g) ℤ →ₐ[ℤ] ℝ).toRingHom
  let ψ := (MvPolynomial.eval v : MvPolynomial (Fin g × Fin g) ℤ →+* ℤ)
  have hφ : φ ∘ (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ) = x := by
    funext p
    simp [φ]
  have hψ : ψ ∘ (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ) = v := by
    funext p
    simp [ψ]
  have h1 : matrixDef_242 A B C D (matrixDef_63 (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ)) = 0 :=
    eq_zero_of_mvpoly_matrix_lem_6 hx (by rw [eq_of_matrix_ring_hom_lem_34, eq_of_ring_hom_lem_189, hφ, aux_sym_8919])
  have h2 : matrixDef_13 A C D (matrixDef_63 (X : Fin g × Fin g → MvPolynomial (Fin g × Fin g) ℤ)) = 0 :=
    eq_zero_of_mvpoly_matrix_lem_6 hx (by rw [eq_of_matrix_ring_hom_lem_21, eq_of_ring_hom_lem_189, hφ, aux_sym_6739])
  constructor
  · have := congrArg ψ.mapMatrix h1
    rwa [eq_of_matrix_ring_hom_lem_34, eq_of_ring_hom_lem_189, hψ, map_zero] at this
  · have := congrArg ψ.mapMatrix h2
    rwa [eq_of_matrix_ring_hom_lem_21, eq_of_ring_hom_lem_189, hψ, map_zero] at this

private lemma eq_of_matrix_lem_255 (A : Matrix (Fin g) (Fin g) ℤ) : A.map (Int.cast : ℤ → ℤ) = A := by
  ext j k
  simp

private lemma eq_of_matrix_lem_635 (A : Matrix (Fin g) (Fin g) ℤ)
    (h : ∀ v : Fin g × Fin g → ℤ, A * matrixDef_63 v = matrixDef_63 v * A) (i j k : Fin g) :
    A j k = if j = k then A i i else 0 := by
  have hoff : ∀ a b : Fin g, a ≠ b → A a b = 0 := by
    intro a b hab
    have := congrArg (fun M => M a b) (h (Pi.single (b, b) 1))
    simp [Matrix.mul_apply, matrixDef_63, Pi.single_apply, hab, mul_add, Finset.sum_add_distrib] at this
    omega
  have hdiag : ∀ a b : Fin g, a ≠ b → A a a = A b b := by
    intro a b hab
    have := congrArg (fun M => M a b) (h (Pi.single (a, b) 1))
    simp [Matrix.mul_apply, matrixDef_63, Pi.single_apply, hab, Ne.symm hab] at this
    omega
  split_ifs with hjk
  · subst hjk
    by_cases hij : j = i
    · rw [hij]
    · exact hdiag j i hij
  · exact hoff j k hjk

private lemma eq_zero_of_matrix_lem_36 (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (h : ∀ v : Fin g × Fin g → ℤ,
      matrixDef_242 A B C D (matrixDef_63 v) = 0 ∧ matrixDef_13 A C D (matrixDef_63 v) = 0) :
    B = 0 ∧ C = 0 ∧ D = A ∧ ∀ v : Fin g × Fin g → ℤ, A * matrixDef_63 v = matrixDef_63 v * A := by
  have aux_sym_6647 : matrixDef_63 (0 : Fin g × Fin g → ℤ) = 0 := by
    ext j k
    simp [matrixDef_63]
  obtain ⟨h_step_3952, h_step_1705⟩ := h 0
  simp only [matrixDef_242, matrixDef_13, eq_of_matrix_lem_255, aux_sym_6647, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, sub_zero] at h_step_3952 h_step_1705
  have hD : D = A := (sub_eq_zero.mp h_step_1705).symm
  have htwo : matrixDef_63 (fun p : Fin g × Fin g => if p.1 = p.2 then (1 : ℤ) else 0) =
      (2 : ℤ) • (1 : Matrix (Fin g) (Fin g) ℤ) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [matrixDef_63]
    · simp [matrixDef_63, hjk, Ne.symm hjk]
  have hC : C = 0 := by
    have aux_sym_6739 := (h fun p => if p.1 = p.2 then (1 : ℤ) else 0).2
    rw [htwo] at aux_sym_6739
    simp only [matrixDef_13, eq_of_matrix_lem_255, hD, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one] at aux_sym_6739
    ext j k
    have hjk := congrArg (fun M => M j k) aux_sym_6739
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hjk
    rw [Matrix.zero_apply]
    omega
  have hB : B = 0 := by
    rw [hC, add_zero] at h_step_3952
    exact h_step_3952
  refine ⟨hB, hC, hD, fun v => ?_⟩
  have aux_sym_8919 := (h v).1
  simp only [matrixDef_242, eq_of_matrix_lem_255, hB, hC, hD, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    sub_zero] at aux_sym_8919
  exact sub_eq_zero.mp aux_sym_8919

private def aux_sym_174 (x : Fin g × Fin g → ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  (matrixDef_63 x).map (↑) + Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)

private lemma aux_lem_27375 (x : Fin g × Fin g → ℝ) : AuxNs1421 (aux_sym_174 x) := by
  refine ⟨Matrix.IsSymm.ext fun j k => ?_, ?_⟩
  · by_cases hjk : j = k
    · rw [hjk]
    · simp [aux_sym_174, matrixDef_63, hjk, Ne.symm hjk, add_comm]
  · have aux_sym_6739 : (aux_sym_174 x).map Complex.im = 1 := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        simp [aux_sym_174, matrixDef_63]
      · simp [aux_sym_174, matrixDef_63, hjk]
    rw [aux_sym_6739]
    exact Matrix.PosDef.one

private lemma complex_of_matrix_lem_37 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ≠ 0) (h : matrixComplexDef_3 γ τ = τ) :
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      τ * matrixComplexDef_27 γ τ := by
  unfold matrixComplexDef_3 at h
  by_cases hd : IsUnit (matrixComplexDef_27 γ τ).det
  · calc _ = (_ * (matrixComplexDef_27 γ τ)⁻¹) * matrixComplexDef_27 γ τ := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
      _ = τ * matrixComplexDef_27 γ τ := by rw [h]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hd, Matrix.mul_zero] at h
    exact absurd h.symm hτ

private lemma eq_zero_of_matrix_complex_lem_27 (A B C D : Matrix (Fin g) (Fin g) ℤ) (X : Matrix (Fin g) (Fin g) ℝ)
    (h : A.map (Int.cast : ℤ → ℂ) * (X.map (↑) + Complex.I • 1) + B.map Int.cast =
      (X.map (↑) + Complex.I • 1) *
        (C.map Int.cast * (X.map (↑) + Complex.I • 1) + D.map Int.cast)) :
    matrixDef_242 A B C D X = 0 ∧ matrixDef_13 A C D X = 0 := by
  let φ := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hcast : ∀ M : Matrix (Fin g) (Fin g) ℤ, M.map (Int.cast : ℤ → ℂ) = φ (M.map Int.cast) := by
    intro M
    ext j k
    simp [φ]
  have hX : X.map (↑) = φ X := rfl
  have key : φ (matrixDef_242 A B C D X) + Complex.I • φ (matrixDef_13 A C D X) = 0 := by
    rw [hcast, hcast, hcast, hcast, hX, ← sub_eq_zero] at h
    rw [← h]
    simp only [matrixDef_242, matrixDef_13, map_add, map_sub, map_mul, mul_add, add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_sub, smul_smul,
      Complex.I_mul_I, Matrix.mul_assoc]
    module
  refine ⟨?_, ?_⟩ <;> ext j k
  · have := congrArg Complex.re (congrArg (fun M => M j k) key)
    simpa [φ] using this
  · have := congrArg Complex.im (congrArg (fun M => M j k) key)
    simpa [φ] using this

theorem aux_lem_32277 : matrixComplexDef_167 := by
  intro g
  obtain ⟨x, hx⟩ := aux_exists_lem_320 (Fin g × Fin g)
  refine ⟨aux_sym_174 x, aux_lem_27375 x, fun γ hγ hfix => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · left
    ext i
    rcases i with i | i <;> exact i.elim0
  have hτ : aux_sym_174 x ≠ 0 := by
    intro h0
    have := congrArg (fun M => (M ⟨0, hg⟩ ⟨0, hg⟩).im) h0
    simp [aux_sym_174] at this
  have heq := complex_of_matrix_lem_37 hτ hfix
  have h_step_1782 : ∀ M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ = M.toBlocks₁₁.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ = M.toBlocks₁₂.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ = M.toBlocks₂₁.map Int.cast ∧
      (M.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ = M.toBlocks₂₂.map Int.cast :=
    fun M => ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h_step_11541, h12, h21, h_step_11716⟩ := h_step_1782 γ
  unfold matrixComplexDef_27 at heq
  rw [h_step_11541, h12, h21, h_step_11716] at heq
  obtain ⟨aux_sym_8919, aux_sym_6739⟩ := eq_zero_of_matrix_complex_lem_27 _ _ _ _ _ heq
  obtain ⟨hB, hC, hD, hcomm⟩ := eq_zero_of_matrix_lem_36 _ _ _ _
    (eq_zero_of_matrix_lem_24 hx _ _ _ _ aux_sym_8919 aux_sym_6739)
  have hA : γ.toBlocks₁₁ = γ.toBlocks₁₁ ⟨0, hg⟩ ⟨0, hg⟩ • 1 := by
    ext j k
    rw [eq_of_matrix_lem_635 _ hcomm ⟨0, hg⟩ j k]
    by_cases hjk : j = k <;> simp [hjk]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, γ.toBlocks₁₁ = c • 1 := ⟨_, hA⟩
  have h_step_3152 : γ = c • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks γ]
    rw [hB, hC, hD, hc, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  rw [SymplecticGroup.mem_iff, h_step_3152, transpose_smul, transpose_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at hγ
  have hentry := congrArg (fun M => M (Sum.inl ⟨0, hg⟩) (Sum.inr ⟨0, hg⟩)) hγ
  simp only [Matrix.smul_apply, Matrix.J, fromBlocks_apply₁₂, Matrix.neg_apply,
    Matrix.one_apply_eq, smul_eq_mul] at hentry
  have hcc : c * c = 1 := by linear_combination -hentry
  rcases mul_self_eq_one_iff.mp hcc with h1 | h1
  · left
    rw [h_step_3152, h1, one_smul]
  · right
    rw [h_step_3152, h1, neg_smul, one_smul]

end aux_sym_5167.aux_sym_6953

