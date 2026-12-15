import Proofs.CoreArithmetic.CoreArithmeticNs2522ComplexAnalyticNs156
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixExistsIdeal

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem core_arithmetic_eq_of_matrix_lem_78 {α β : Type} [Fintype β] (X : Matrix α β ℝ) (x : β → ℝ) :
    X.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X *ᵥ x) i : ℂ) := by
  ext; simp [mulVec, dotProduct]

private theorem matrix_exists_lem_282 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (δ₀ : δ ≠ 0) {E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    {F : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} {L : Matrix (Fin g) (Fin g) ℂ}
    (hF : F.map ((↑) : ℤ → ℝ) = (δ : ℝ) • E) (matrixDef_724 : E * E = E)
    (lin : matrixMatrixDef_136 Ω * E.map ((↑) : ℝ → ℂ) = L * matrixMatrixDef_136 Ω) :
    ∃ c ≤ g, ∃ (W : Matrix (Fin c) (Fin c) ℂ) (A : Matrix (Fin g) (Fin c) ℂ)
      (U : Matrix (Fin g ⊕ Fin g) (Fin c ⊕ Fin c) ℝ) (S : Matrix (Fin c ⊕ Fin c) (Fin g ⊕ Fin g) ℝ), MatrixLinearNs1282 W ∧
      matrixMatrixDef_136 Ω * U.map ((↑) : ℝ → ℂ) = A * matrixMatrixDef_136 W ∧ Uᵀ * -J (Fin g) ℝ * U = -J (Fin c) ℝ ∧
      (∀ x (m : _ → ℤ), U *ᵥ x = (↑) ∘ m → ∃ m' : _ → ℤ, x = (↑) ∘ m') ∧ E * U = U ∧ U * S = E := by
  obtain ⟨c, hc, W, A, U, S, hW, hA, form, US, IsArtinGaloisExistsPred562, int⟩ := matrix_exists_lem_50 Complex.ofRealHom h_step_hyp_61992
    (Int.natCast_ne_zero.2 δ₀) (e := F) (N := L)
    (Matrix.map_injective (Int.cast_injective (α := ℝ)) (by
      have e : ((δ : ℤ) • F).map ((↑) : ℤ → ℝ) = (δ : ℝ) • F.map (↑) := by
        ext
        simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      beta_reduce
      rw [matrix_linear_eq_of_matrix_lem_536, e, hF, Matrix.smul_mul, Matrix.mul_smul, matrixDef_724]))
    (by
      rw [← lin, ← Matrix.mul_smul, ← matrix_eq_lem_2224, hF]
      congr 1
      ext; simp)
  replace US : U * S = E := smul_right_injective _ (Nat.cast_ne_zero.2 δ₀ : (δ : ℝ) ≠ 0) (by
    simpa using US.trans hF)
  exact ⟨c, hc, W, A, U, S, hW, hA, form, int, by rw [← US, Matrix.mul_assoc, IsArtinGaloisExistsPred562, Matrix.mul_one], US⟩

private theorem polynomial_rings_eq_of_matrix_lem_168 {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
    convex_measure_exists_lem_240 W a = matrixMatrixDef_136 W *ᵥ fun i => (Sum.elim a.1 a.2 i : ℝ) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem core_arithmetic_eq_lem_23198 {n : ℕ} (a b : V (Fin n)) :
    sym a b = Sum.elim a.1 a.2 ⬝ᵥ -J (Fin n) ℝ *ᵥ Sum.elim b.1 b.2 := by
  simp [sym, J, fromBlocks_neg, fromBlocks_mulVec, sub_eq_add_neg, neg_mulVec]

theorem ComplexAnalyticNs156.matrix_exists_lem_4 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h : ComplexAnalyticNs156 Ω e) (δ₀ : δ ≠ 0)
    (nat_deg_ne_zero_of_coeff_lem : ∀ l, ∃ l', δ • e (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l') : ∃ c ≤ g, ∃ (Ω' : Matrix (Fin c) (Fin c) ℂ)
      (T : V (Fin c) →ₗ[ℝ] V (Fin g)), MatrixLinearNs2426 Ω Ω' T ∧ LinearMap.range T = LinearMap.range e := by
  let s (n : ℕ) := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ
  have elim {n} (x) : Sum.elim (s n x).1 (s n x).2 = x := Sum.elim_comp_inl_inr x
  have h_eq_hyp_8920 {n} (W) (x) : convex_measure_exists_lem_240 W (s n x) = matrixMatrixDef_136 W *ᵥ fun i => (x i : ℝ) := by rw [polynomial_rings_eq_of_matrix_lem_168, elim]
  have h_eq_hyp_8914 {n} (x y) : sym (s n x) (s n y) = x ⬝ᵥ -J (Fin n) ℝ *ᵥ y := by rw [core_arithmetic_eq_lem_23198, elim, elim]
  have h_eq_hyp_9114 {n} (m : Fin n ⊕ Fin n → ℤ) : s n ((↑) ∘ m) = polynomial_rings_ne_zero_of_matrix_abs_lem (m ∘ .inl, m ∘ .inr) := rfl
  have h_eq_hyp_1770 {n} (l) : polynomial_rings_ne_zero_of_matrix_abs_lem l = s n ((↑) ∘ Sum.elim l.1 l.2) := rfl
  let E := LinearMap.toMatrix' ((s g).symm.toLinearMap ∘ₗ e ∘ₗ (s g).toLinearMap)
  have hE (x) : e (s g x) = s g (E *ᵥ x) := by
    rw [LinearMap.toMatrix'_mulVec]
    exact ((s g).apply_symm_apply _).symm
  choose f hf using fun i : Fin g ⊕ Fin g => nat_deg_ne_zero_of_coeff_lem (Pi.single i 1 ∘ .inl, Pi.single i 1 ∘ .inr)
  obtain ⟨L, hL⟩ := h.linear
  obtain ⟨c, hc, W, A, U, S, hW, hA, form, int, mvpolyPolySuppDef_14, US⟩ := matrix_exists_lem_282 h_step_hyp_61992 δ₀ (E := E) (L := L)
    (F := of fun k i => Sum.elim (f i).1 (f i).2 k)
    (by
      ext k i
      have := hf i
      rw [← h_eq_hyp_9114, hE, h_eq_hyp_1770, ← map_nsmul] at this
      simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun ((s g).injective this) k).symm)
    (ext_iff_mulVec.2 fun x => (s g).injective (by rw [← mulVec_mulVec, ← hE, ← hE, h.idempotent]))
    (by
      ext k i
      have := hL (s g (Pi.single i 1))
      rw [hE, h_eq_hyp_8920, h_eq_hyp_8920, ← core_arithmetic_eq_of_matrix_lem_78, mulVec_mulVec, mulVec_mulVec] at this
      simpa [mulVec, dotProduct, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)] using congrFun this k)
  have hT (x) : ((s g).toLinearMap ∘ₗ toLin' U ∘ₗ (s c).symm.toLinearMap) (s c x) = s g (U *ᵥ x) := by simp
  generalize (s g).toLinearMap ∘ₗ toLin' U ∘ₗ (s c).symm.toLinearMap = T at hT
  refine ⟨c, hc, W, T, ⟨hW, ⟨A, (s c).surjective.forall.2 fun x => ?_⟩, (s c).surjective.forall₂.2 fun x y => ?_,
    (s c).surjective.forall.2 fun x l k => ?_⟩, le_antisymm ?_ ?_⟩
  · rw [hT, h_eq_hyp_8920, h_eq_hyp_8920, ← core_arithmetic_eq_of_matrix_lem_78, mulVec_mulVec, mulVec_mulVec, hA]
  · rw [hT, hT, h_eq_hyp_8914, h_eq_hyp_8914, ← vecMul_transpose U, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, form]
  · rw [hT, h_eq_hyp_1770] at k
    obtain ⟨m, rfl⟩ := int x _ ((s g).injective k)
    exact ⟨_, h_eq_hyp_9114 m⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (s c).surjective a
    exact ⟨s g (U *ᵥ x), by rw [hE, hT, mulVec_mulVec, mvpolyPolySuppDef_14]⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (s g).surjective a
    exact ⟨s c (S *ᵥ x), by rw [hE, hT, mulVec_mulVec, US]⟩

end CoreArithmeticNs2522
