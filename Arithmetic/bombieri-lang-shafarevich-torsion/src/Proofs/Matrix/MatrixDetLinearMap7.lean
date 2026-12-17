import Proofs.Matrix.MatrixDetFinrankLe
import Proofs.Matrix.MatrixSubmoduleAlgHomExists
import Proofs.MvPolynomial.MvpolyMatrixSubmodule26
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq7

namespace AuxNs4304.AuxNs98.AuxNs6016

open AuxNs2092.K Matrix
open scoped ComplexOrder

private theorem complex_of_matrix_lem_9 {g : ℕ} {κ : Type} [Fintype κ] (H : Matrix (Fin g) (Fin g) ℂ)
    (P : Matrix (Fin g) κ ℂ) (x y : κ → ℝ) :
    (aux_sym_2950.T.aux_sym_106 H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im =
      y ⬝ᵥ (Pᴴ * H * P).map Complex.im *ᵥ x := by
  have hs : star (fun i => (y i : ℂ)) = fun i => (y i : ℂ) := funext fun i => by simp
  rw [aux_sym_2950.T.aux_sym_106, star_mulVec, hs, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

theorem matrix_det_ne_zero_lem_18 {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : aux_sym_2950.T.AuxNs420 Λ) {H : Matrix (Fin g) (Fin g) ℂ}
    (pos : H.PosDef) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (aux_sym_2950.T.aux_sym_106 H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (k : ℕ), aux_sym_4990 Ω ∧ N.det ≠ 0 ∧ k ≠ 0 ∧
      (∀ a, N *ᵥ aux_sym_5201 Ω a ∈ Λ → ∃ l, a = aux_sym_5846 l) ∧ (∀ l, N *ᵥ aux_sym_5201 Ω (k • aux_sym_5846 l) ∈ Λ) ∧
      ∀ a b, (aux_sym_2950.T.aux_sym_106 H (N *ᵥ aux_sym_5201 Ω a) (N *ᵥ aux_sym_5201 Ω b)).im = sym a b := by
  have := hΛ.1
  obtain ⟨P, j, hj, mem⟩ := aux_lem_14200 Λ hΛ.2
  have basis (a : AuxNs257 g) : P *ᵥ (fun i => ((Pi.single a (1 : ℝ) : AuxNs257 g → ℝ) i : ℂ)) ∈ Λ :=
    (mem _).2 ⟨Pi.single a 1, congrArg _ (funext fun i => by by_cases h : i = a <;> simp [h])⟩
  choose D hD using fun a b => int _ (basis a) _ (basis b)
  let E : Matrix (AuxNs257 g) (AuxNs257 g) ℤ := of D
  have hE (x y : AuxNs257 g → ℝ) :
      x ⬝ᵥ E.map ((↑) : ℤ → ℝ) *ᵥ y = (aux_sym_2950.T.aux_sym_106 H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im := by
    have e : E.map ((↑) : ℤ → ℝ) = ((Pᴴ * H * P).map Complex.im)ᵀ := by
      ext a b
      have := hD a b
      rw [complex_of_matrix_lem_9] at this
      simpa [E, mulVec_single_one, transpose_apply] using this.symm
    rw [complex_of_matrix_lem_9, e, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have alt : Eᵀ = -E := by
    ext a b
    have := hD b a
    rw [aux_sym_2950.T.MvpolyMatrixNs57.complex_eq_lem_631 pos.1, Complex.conj_im, hD a b] at this
    simp only [transpose_apply, neg_apply, E, of_apply]
    exact_mod_cast this.symm
  have h_step_30343 (x : AuxNs257 g → ℝ) :
      (P *ᵥ fun i => ((j *ᵥ x) i : ℂ)) = Complex.I • (P *ᵥ fun i => (x i : ℂ)) := by
    rw [← smul_mulVec, ← hj.1, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  have h_step_34832 (x y : AuxNs257 g → ℝ) : x ⬝ᵥ (jᵀ * E.map ((↑) : ℤ → ℝ)) *ᵥ y =
      (aux_sym_2950.T.aux_sym_106 H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).re := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hE, h_step_30343]
    simp [aux_sym_2950.T.aux_sym_106, mulVec_smul, dotProduct_smul]
  have aux_sym_8919 (z y : Fin g → ℂ) : (aux_sym_2950.T.aux_sym_106 H y z).re = (aux_sym_2950.T.aux_sym_106 H z y).re := by
    rw [aux_sym_2950.T.MvpolyMatrixNs57.complex_eq_lem_631 pos.1, Complex.conj_re]
  have aux_sym_9349 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x x0 => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext a b
      have := h_step_34832 (Pi.single b 1) (Pi.single a 1)
      rw [aux_sym_8919, ← h_step_34832] at this
      simpa [mulVec_single_one, transpose_apply] using this
    · rw [star_trivial, h_step_34832]
      have z : (P *ᵥ fun i => (x i : ℂ)) ≠ 0 := fun h => x0 (hj.2.1 (h.trans ((mulVec_zero P).symm.trans (congrArg _ (funext fun i => by simp)))))
      exact (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 pos).2 z)).1
  obtain ⟨Ω, N, C, h_step_54887, hN, hP, hC⟩ := matrix_det_ne_zero_lem_33 hj alt aux_sym_9349
  have det := aux_sym_9349.det_pos.ne'
  have cast (X : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_step_47143 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨Q, hper⟩ := h_step_54887.aux_lem_29120
  let T : (AuxNs257 g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ aux_sym_5201 Ω (T x) = P *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, aux_sym_5201]
    congr 3 <;> exact funext fun i => by simp [T, aux_sym_822, mulVec, dotProduct]
  have h_step_6662 (m : AuxNs257 g → ℤ) : T (fun i => m i) = aux_sym_5846 ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, aux_sym_5846, mulVec, dotProduct]
  have aux_sym_3339 : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let φ : V (Fin g) →+ (Fin g → ℂ) := N.mulVecLin.toAddMonoidHom.comp Q.toLinearEquiv.toAddMonoidHom
  have hφ (a) : φ a = N *ᵥ aux_sym_5201 Ω a := by rw [← hper]; rfl
  have h_step_28874 (m : AuxNs257 g → ℤ) : N *ᵥ aux_sym_5201 Ω (T fun i => m i) ∈ Λ := by
    rw [hT]
    exact (mem _).2 ⟨m, by simp⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have aux_sym_1139 : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp
    (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 h_step_47143)).isUnit))
  refine ⟨Ω, N, C.det.natAbs, h_step_54887, hN, Int.natAbs_ne_zero.2 h_step_47143, fun a ha => ?_, fun l => ?_, fun a b => ?_⟩
  · obtain ⟨m, hm⟩ := (mem _).1 ha
    refine ⟨_, (Q.injective ?_).trans (h_step_6662 m)⟩
    rw [hper]
    exact aux_sym_3339 (by rw [hm, hT]; simp)
  · have h := h_step_28874 (C.adjugate *ᵥ Sum.elim l.1 l.2)
    rw [h_step_6662, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      show aux_sym_5846 _ = C.det • aux_sym_5846 l by ext <;> simp [aux_sym_5846], ← hφ, map_zsmul] at h
    rw [← hφ, map_nsmul]
    rcases Int.natAbs_eq C.det with e | e
    · rwa [e, natCast_zsmul] at h
    · rwa [e, neg_smul, natCast_zsmul, neg_mem_iff] at h
  · obtain ⟨x, rfl⟩ := aux_sym_1139 a
    obtain ⟨y, rfl⟩ := aux_sym_1139 b
    rw [hT, hT, hsym, hE]

end AuxNs4304.AuxNs98.AuxNs6016
