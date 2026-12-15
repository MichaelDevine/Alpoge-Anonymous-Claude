module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.MatrixLinear.CoreArithmeticNs2054Matrix186
public import Proofs.ArtinGalois.PolynomialRingsNs858ArtinGaloisMem
public import Proofs.ArtinGalois.ArtinGaloisNs2334Le56

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.ArtinGaloisNs2334
open AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm

def matrixDef_412 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F : Fin n → Derivation ℚ L L) (w : Fin n → K) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun a j => F j (algebraMap K L (w a)) / algebraMap K L (w a)

theorem sum_eq_lem_1338 (ext : MatrixLinearNs2526.PolynomialRingsStruct226) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) (hT : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Derivation ℚ L L) (w : P.K) :
    F (algebraMap P.K L w) = ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.deriv_sum_eq_of_coeff_lem c w) := by
  classical
  have h_step_hyp_44922 := (MatrixLinearNs2526.MatrixLinearFieldNs2.matrix_linear_iff_lem_1084 _).2 (artin_galois_prop_lem_1462 hP)
  let d₁ : Fin P.n → Derivation ℚ P.K L := fun c => (Algebra.linearMap P.K L).compDer (P.deriv_sum_eq_of_coeff_lem c)
  have hd₁ : ∀ c v, d₁ c v = algebraMap P.K L (P.deriv_sum_eq_of_coeff_lem c v) := fun _ _ => rfl
  let d : Derivation ℚ P.K L :=
    F.compAlgebraMap P.K - ∑ c, F (algebraMap P.K L (P.x (T c))) • d₁ c
  have hd : ∀ v, d v = F (algebraMap P.K L v) -
      ∑ c, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.deriv_sum_eq_of_coeff_lem c v) := by
    intro v
    have hs : ∀ s : Finset (Fin P.n), (∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) • d₁ c) v =
        ∑ c ∈ s, F (algebraMap P.K L (P.x (T c))) * algebraMap P.K L (P.deriv_sum_eq_of_coeff_lem c v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, ih,
          Derivation.smul_apply, smul_eq_mul, hd₁]
    simp only [d, Derivation.sub_apply, Derivation.compAlgebraMap_apply, hs]
  have h0 := ext P.K ⊥ L (Fin P.n) (P.x ∘ T) h_step_hyp_44922 d ?_ ?_
  · have := hd w
    rw [h0, Derivation.zero_apply] at this
    exact sub_eq_zero.1 this.symm
  · intro v core_arithmetic_eq_lem_15176
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 core_arithmetic_eq_lem_15176
    exact Derivation.map_algebraMap _ q
  · intro b
    rw [hd, sub_eq_zero, Finset.sum_eq_single b]
    · simp [hT b b]
    · intro c _ hcb
      simp [hT b c, Ne.symm hcb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

theorem sum_eq_lem_304 (dual : MatrixLinearNs2526.PolynomialRingsStruct130) (ext : MatrixLinearNs2526.PolynomialRingsStruct226)
    {M ι : Type} [Field M] [CharZero M] [Fintype ι] [DecidableEq ι] (ξ : ι → M)
    (hξ : IsTranscendenceBasis ℚ ξ) :
    ∃ F : ι → Derivation ℚ M M, (∀ j k, F j (ξ k) = if j = k then ξ k else 0) ∧
      ∀ (D : Derivation ℚ M M) (z : M), D z = ∑ j, D (ξ j) / ξ j * F j z := by
  obtain ⟨complexAnalyticDef_62, -, h_le_hyp_4568⟩ := dual M ⊥ ι ξ ((MatrixLinearNs2526.MatrixLinearFieldNs2.matrix_linear_iff_lem_1084 ξ).2 hξ)
  have h_ne_zero_hyp_416 : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ M M := fun j => ξ j • complexAnalyticDef_62 j
  have h_step_hyp_60260 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * complexAnalyticDef_62 j (ξ k) = _
    rw [h_le_hyp_4568]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  refine ⟨F, h_step_hyp_60260, fun D z => ?_⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext M ⊥ M ι ξ ((MatrixLinearNs2526.MatrixLinearFieldNs2.matrix_linear_iff_lem_1084 ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, MatrixLinearNs2526.MatrixLinearFieldNs2.sum_mem_lem_590, sub_eq_zero]
      simp_rw [h_step_hyp_60260]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h),
        div_mul_cancel₀ _ (h_ne_zero_hyp_416 k)]
  conv_lhs => rw [hsum]
  rw [MatrixLinearNs2526.MatrixLinearFieldNs2.sum_mem_lem_590]

theorem det_prod_eq_lem_2 (ext : MatrixLinearNs2526.PolynomialRingsStruct226) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) (hT : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) {L : Type} [Field L]
    [CharZero L] [Algebra P.K L] (F : Fin P.n → Derivation ℚ L L) (w : Fin P.n → P.K) :
    (matrixDef_412 F w).det = algebraMap P.K L (P.matrixDetDef_90 w) *
      (∏ c, algebraMap P.K L (P.x (T c))) * (matrixDef_412 F (P.x ∘ T)).det := by
  have h : matrixDef_412 F w = (algebraMap P.K L).mapMatrix (PolynomialRingsNs858.CoreArithmeticNs2054.matrixDef_186 P w) *
      Matrix.diagonal (fun c => algebraMap P.K L (P.x (T c))) * matrixDef_412 F (P.x ∘ T) := by
    ext a j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, matrixDef_412, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      PolynomialRingsNs858.CoreArithmeticNs2054.matrixDef_186, Function.comp_apply]
    rw [sum_eq_lem_1338 ext hP hT (F j) (w a), Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : algebraMap P.K L (P.x (T c)) ≠ 0 := (map_ne_zero _).2 (P.x_ne _)
    rw [map_div₀]
    field_simp
  rw [h, Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, Matrix.det_diagonal]
  rfl

theorem det_eq_lem_182 {P : Pair} (u : Fin P.n → P.K) (hu : P.matrixDetDef_90 u ≠ 0) {L : Type}
    [Field L] [CharZero L] [Algebra P.K L] (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ l a, D l (algebraMap P.K L a) = algebraMap P.K L (PolynomialRingsNs858.CoreArithmeticNs2054.sumDef_398 P u l a))
    (w : Fin P.n → P.K) :
    (matrixDef_412 D w).det = algebraMap P.K L (P.matrixDetDef_90 w / P.matrixDetDef_90 u) := by
  have h : matrixDef_412 D w = (algebraMap P.K L).mapMatrix
      (Matrix.of fun l i => PolynomialRingsNs858.CoreArithmeticNs2054.sumDef_398 P u i (w l) / w l) := by
    ext l i
    simp [matrixDef_412, hD, map_div₀]
  rw [h, ← RingHom.map_det, PolynomialRingsNs858.CoreArithmeticNs2054.matrix_det_eq_lem_196 P u hu w, mul_div_assoc,
    div_self hu, mul_one]

theorem artin_galois_eq_of_sum_lem_14 {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {n : ℕ}
    (F D : Fin n → Derivation ℚ L L) (ξ : Fin n → L)
    (hD : ∀ l z, D l z = ∑ k, D l (ξ k) / ξ k * F k z) (w : Fin n → K) :
    matrixDef_412 D w = matrixDef_412 F w * matrixDef_412 D ξ := by
  ext a l
  simp only [matrixDef_412, Matrix.mul_apply, Matrix.of_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hD l, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.ArtinGaloisNs2334
