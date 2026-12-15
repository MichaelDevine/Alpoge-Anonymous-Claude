import Proofs.MatrixLinear.CoreArithmeticNs2522FinrankLe108
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart8
import Proofs.WittSubspace.TAbelianHeightsNs22
import Proofs.WittSubspace.TPow

namespace CoreArithmeticNs2522.AbelianHeightsNs4.SchemesCurvesNs854

open CoreArithmeticNs1168.K Matrix
open scoped ComplexOrder

private theorem matrix_linear_eq_of_matrix_lem_134 {g : ℕ} {κ : Type} [Fintype κ] (H : Matrix (Fin g) (Fin g) ℂ)
    (P : Matrix (Fin g) κ ℂ) (x y : κ → ℝ) :
    (SchemesCurvesNs286.T.coreArithmeticDef_20 H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im =
      y ⬝ᵥ (Pᴴ * H * P).map Complex.im *ᵥ x := by
  have hs : star (fun i => (y i : ℂ)) = fun i => (y i : ℂ) := funext fun i => by simp
  rw [SchemesCurvesNs286.T.coreArithmeticDef_20, star_mulVec, hs, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

theorem matrix_det_exists_lem_24 {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : SchemesCurvesNs286.T.AbelianHeightsNs22 Λ) {H : Matrix (Fin g) (Fin g) ℂ}
    (pos : H.PosDef) (int : ∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (SchemesCurvesNs286.T.coreArithmeticDef_20 H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (k : ℕ), MatrixLinearNs1282 Ω ∧ N.det ≠ 0 ∧ k ≠ 0 ∧
      (∀ a, N *ᵥ convex_measure_exists_lem_240 Ω a ∈ Λ → ∃ l, a = polynomial_rings_ne_zero_of_matrix_abs_lem l) ∧ (∀ l, N *ᵥ convex_measure_exists_lem_240 Ω (k • polynomial_rings_ne_zero_of_matrix_abs_lem l) ∈ Λ) ∧
      ∀ a b, (SchemesCurvesNs286.T.coreArithmeticDef_20 H (N *ᵥ convex_measure_exists_lem_240 Ω a) (N *ᵥ convex_measure_exists_lem_240 Ω b)).im = sym a b := by
  have := hΛ.1
  obtain ⟨P, j, hj, mem⟩ := matrix_linear_eq_of_submodule_matrix_lem_20 Λ hΛ.2
  have basis (a : ConvexMeasureNs60 g) : P *ᵥ (fun i => ((Pi.single a (1 : ℝ) : ConvexMeasureNs60 g → ℝ) i : ℂ)) ∈ Λ :=
    (mem _).2 ⟨Pi.single a 1, congrArg _ (funext fun i => by by_cases h : i = a <;> simp [h])⟩
  choose D hD using fun a b => int _ (basis a) _ (basis b)
  let E : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ := of D
  have hE (x y : ConvexMeasureNs60 g → ℝ) :
      x ⬝ᵥ E.map ((↑) : ℤ → ℝ) *ᵥ y = (SchemesCurvesNs286.T.coreArithmeticDef_20 H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).im := by
    have e : E.map ((↑) : ℤ → ℝ) = ((Pᴴ * H * P).map Complex.im)ᵀ := by
      ext a b
      have := hD a b
      rw [matrix_linear_eq_of_matrix_lem_134] at this
      simpa [E, mulVec_single_one, transpose_apply] using this.symm
    rw [matrix_linear_eq_of_matrix_lem_134, e, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have alt : Eᵀ = -E := by
    ext a b
    have := hD b a
    rw [SchemesCurvesNs286.T.WittSubspaceNs1196.diff_exists_lem_4 pos.1, Complex.conj_im, hD a b] at this
    simp only [transpose_apply, neg_apply, E, of_apply]
    exact_mod_cast this.symm
  have h_step_hyp_34420 (x : ConvexMeasureNs60 g → ℝ) :
      (P *ᵥ fun i => ((j *ᵥ x) i : ℂ)) = Complex.I • (P *ᵥ fun i => (x i : ℂ)) := by
    rw [← smul_mulVec, ← hj.1, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  have h_le_hyp_9772 (x y : ConvexMeasureNs60 g → ℝ) : x ⬝ᵥ (jᵀ * E.map ((↑) : ℤ → ℝ)) *ᵥ y =
      (SchemesCurvesNs286.T.coreArithmeticDef_20 H (P *ᵥ fun i => (x i : ℂ)) (P *ᵥ fun i => (y i : ℂ))).re := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hE, h_step_hyp_34420]
    simp [SchemesCurvesNs286.T.coreArithmeticDef_20, mulVec_smul, dotProduct_smul]
  have core_arithmetic_eq_of_has_deriv_lem_2 (z y : Fin g → ℂ) : (SchemesCurvesNs286.T.coreArithmeticDef_20 H y z).re = (SchemesCurvesNs286.T.coreArithmeticDef_20 H z y).re := by
    rw [SchemesCurvesNs286.T.WittSubspaceNs1196.diff_exists_lem_4 pos.1, Complex.conj_re]
  have matrix_linear_eq_of_abs_lem_16 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x x0 => ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext a b
      have := h_le_hyp_9772 (Pi.single b 1) (Pi.single a 1)
      rw [core_arithmetic_eq_of_has_deriv_lem_2, ← h_le_hyp_9772] at this
      simpa [mulVec_single_one, transpose_apply] using this
    · rw [star_trivial, h_le_hyp_9772]
      have z : (P *ᵥ fun i => (x i : ℂ)) ≠ 0 := fun h => x0 (hj.2.1 (h.trans ((mulVec_zero P).symm.trans (congrArg _ (funext fun i => by simp)))))
      exact (Complex.pos_iff.1 ((posDef_iff_dotProduct_mulVec.1 pos).2 z)).1
  obtain ⟨Ω, N, C, h_step_hyp_61992, hN, hP, hC⟩ := matrix_det_exists_lem_32 hj alt matrix_linear_eq_of_abs_lem_16
  have det := matrix_linear_eq_of_abs_lem_16.det_pos.ne'
  have cast (X : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have h_det_hyp_84 : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨Q, hper⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  let T : (ConvexMeasureNs60 g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ convex_measure_exists_lem_240 Ω (T x) = P *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, convex_measure_exists_lem_240]
    congr 3 <;> exact funext fun i => by simp [T, artinGaloisDef_132, mulVec, dotProduct]
  have h_step_hyp_7594 (m : ConvexMeasureNs60 g → ℤ) : T (fun i => m i) = polynomial_rings_ne_zero_of_matrix_abs_lem ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, polynomial_rings_ne_zero_of_matrix_abs_lem, mulVec, dotProduct]
  have inj_zmod_exists_lem : Function.Injective N.mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let φ : V (Fin g) →+ (Fin g → ℂ) := N.mulVecLin.toAddMonoidHom.comp Q.toLinearEquiv.toAddMonoidHom
  have hφ (a) : φ a = N *ᵥ convex_measure_exists_lem_240 Ω a := by rw [← hper]; rfl
  have h_mem_hyp_2216 (m : ConvexMeasureNs60 g → ℤ) : N *ᵥ convex_measure_exists_lem_240 Ω (T fun i => m i) ∈ Λ := by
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
  have combinatorics_graph_eq_lem_462 : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp
    (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 h_det_hyp_84)).isUnit))
  refine ⟨Ω, N, C.det.natAbs, h_step_hyp_61992, hN, Int.natAbs_ne_zero.2 h_det_hyp_84, fun a ha => ?_, fun l => ?_, fun a b => ?_⟩
  · obtain ⟨m, hm⟩ := (mem _).1 ha
    refine ⟨_, (Q.injective ?_).trans (h_step_hyp_7594 m)⟩
    rw [hper]
    exact inj_zmod_exists_lem (by rw [hm, hT]; simp)
  · have h := h_mem_hyp_2216 (C.adjugate *ᵥ Sum.elim l.1 l.2)
    rw [h_step_hyp_7594, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      show polynomial_rings_ne_zero_of_matrix_abs_lem _ = C.det • polynomial_rings_ne_zero_of_matrix_abs_lem l by ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem], ← hφ, map_zsmul] at h
    rw [← hφ, map_nsmul]
    rcases Int.natAbs_eq C.det with e | e
    · rwa [e, natCast_zsmul] at h
    · rwa [e, neg_smul, natCast_zsmul, neg_mem_iff] at h
  · obtain ⟨x, rfl⟩ := combinatorics_graph_eq_lem_462 a
    obtain ⟨y, rfl⟩ := combinatorics_graph_eq_lem_462 b
    rw [hT, hT, hsym, hE]

end CoreArithmeticNs2522.AbelianHeightsNs4.SchemesCurvesNs854
