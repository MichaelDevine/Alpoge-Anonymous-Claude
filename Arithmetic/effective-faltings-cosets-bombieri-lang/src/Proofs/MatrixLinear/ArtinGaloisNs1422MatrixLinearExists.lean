module
public import Proofs.PolynomialRings.ArtinGaloisNs1422MvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422

open MvPolynomial Matrix

private lemma matrix_linear_exists_of_mvpoly_poly_lem_74 {ι K : Type} [Field K] {q : ℕ} (f : ι → MvPolynomial (Fin (q + 1)) K)
    (hz : ∀ t : Fin (q + 1) → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) : ∃ a, f a ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := congrFun (hz (fun _ => 1) (fun a => by simp [h a])) 0
  simp at h1

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 {K : Type} [Field K] [Infinite K] {q : ℕ} {p : MvPolynomial (Fin (q + 1)) K}
    (hp : p ≠ 0) : ∃ v : Fin (q + 1) → K, eval v p ≠ 0 ∧ v 0 ≠ 0 := by
  have hX : p * X 0 ≠ 0 := mul_ne_zero hp (X_ne_zero 0)
  by_contra h
  push Not at h
  refine hX (MvPolynomial.funext fun v => ?_)
  rw [map_mul, eval_X, map_zero]
  by_cases core_arithmetic_eq_lem_15176 : eval v p = 0
  · rw [core_arithmetic_eq_lem_15176, zero_mul]
  · rw [h v core_arithmetic_eq_lem_15176, mul_zero]

private def matrixDef_402 {K : Type} [Field K] {q : ℕ} (v : Fin (q + 1) → K) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) K :=
  fun i j => if j = 0 then v i else if i = j then 1 else 0

private lemma det_eq_lem_276 {K : Type} [Field K] {q : ℕ} (v : Fin (q + 1) → K) :
    (matrixDef_402 v).det = v 0 := by
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_succ]
    simp [matrixDef_402, Fin.succ_ne_zero]
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    have hj : j ≠ 0 := ((Fin.zero_le i).trans_lt hij).ne'
    simp [matrixDef_402, hj, hij.ne]

theorem polynomial_rings_eq_lem_4540 : MvpolyPolyCoeffStruct34 := by
  intro hL q m N h_step_hyp_18768 ι K _ _ _ f hf hz g hg
  obtain ⟨a₀, ha₀⟩ := matrix_linear_exists_of_mvpoly_poly_lem_74 f hz
  obtain ⟨v, hc, abs_sum_le_lem_246⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 ha₀
  set A := matrixDef_402 v with h_step_hyp_60346
  set c := eval v (f a₀) with h_step_hyp_53444
  have hA : IsUnit A.det := by rw [det_eq_lem_276]; exact abs_sum_le_lem_246.isUnit
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  set f' : ι → MvPolynomial (Fin (q + 1)) K := fun b => C c⁻¹ * mvpolyPolyMatrixDef_76 A (f b) with h_step_hyp_57032
  have hf' : ∀ b, (f' b).IsHomogeneous m := fun b =>
    ((hL K (q + 1) A A (f b)).2.2.1 m (hf b)).C_mul c⁻¹
  have hz' : ∀ t : Fin (q + 1) → AlgebraicClosure K, (∀ b, aeval t (f' b) = 0) → t = 0 := by
    intro t ht
    have hs : ∀ b, aeval (A.map (algebraMap K (AlgebraicClosure K)) *ᵥ t) (f b) = 0 := by
      intro b
      have h1 := ht b
      rw [h_step_hyp_57032, map_mul, aeval_C, (hL K (q + 1) A A (f b)).2.2.2.1 (AlgebraicClosure K) t] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · simp [hc] at h
      · have matrix_linear_exists_lem_288 : A.map (algebraMap K (AlgebraicClosure K)) *ᵥ t =
            fun i => ∑ j, algebraMap K (AlgebraicClosure K) (A i j) * t j :=
          funext fun i => by simp [Matrix.mulVec, dotProduct]
        rw [matrix_linear_exists_lem_288]
        exact h
    have h0 := hz _ hs
    calc t = (A⁻¹ * A).map (algebraMap K (AlgebraicClosure K)) *ᵥ t := by
          rw [hBA, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      _ = (A⁻¹).map (algebraMap K (AlgebraicClosure K)) *ᵥ (A.map (algebraMap K (AlgebraicClosure K)) *ᵥ t) := by
          rw [Matrix.map_mul, Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hmonic : ∃ b, (f' b).coeff (Finsupp.single 0 m) = 1 := by
    refine ⟨a₀, ?_⟩
    have h1 := (hL K (q + 1) A A (f a₀)).2.2.2.2 m (Nat.succ_pos q) (hf a₀)
    rw [Fin.zero_eta] at h1
    have hcol : (fun i => A i 0) = v := funext fun i => by simp [h_step_hyp_60346, matrixDef_402]
    rw [h_step_hyp_57032, coeff_C_mul, h1, hcol, ← h_step_hyp_53444, inv_mul_cancel₀ hc]
  have hg' := h_step_hyp_18768 ι K f' hf' hz' hmonic (mvpolyPolyMatrixDef_76 A g) ((hL K (q + 1) A A g).2.2.1 N hg)
  have key : mvpolyPolyMatrixDef_76 A⁻¹ (mvpolyPolyMatrixDef_76 A g) = g := by
    rw [(hL K (q + 1) A A⁻¹ g).1, hAB, (hL K (q + 1) 1 1 g).2.1]
  rw [← key]
  have h1 := Ideal.mem_map_of_mem (mvpolyPolyMatrixDef_76 A⁻¹) hg'
  rw [Ideal.map_span] at h1
  refine (Ideal.span_le.mpr ?_) h1
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  have hC : mvpolyPolyMatrixDef_76 A⁻¹ (C c⁻¹) = C c⁻¹ := by simp [mvpolyPolyMatrixDef_76]
  rw [h_step_hyp_57032, map_mul, hC, (hL K (q + 1) A A⁻¹ (f b)).1, hAB, (hL K (q + 1) 1 1 (f b)).2.1]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b, rfl⟩)

end Arithmetic2.AbelianHeightsStateNs.ArtinGaloisNs1422
