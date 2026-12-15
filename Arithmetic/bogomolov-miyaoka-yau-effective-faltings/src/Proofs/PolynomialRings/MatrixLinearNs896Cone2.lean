import Proofs.MatrixLinear.MatrixLinearNs896MatrixLinearNs2034
import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureEventually

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs896
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} {n : ℕ} {U : MatrixLinearNs626 X n} {ι : Type}

def cone_2 (U : MatrixLinearNs626 X n) (W : ι → X → ℂ) : Set (ι → ℂ) := {z | ∃ x ∈ U.Ω, ∃ s : ℂ, z = s • fun i => W i x}

private theorem mvpoly_poly_eq_lem_1340 [TopologicalSpace X] {W : ι → X → ℂ} (hW : ∀ i, U.ComplexAnalyticNs154 (W i)) (s : ℂ)
    (P : MvPolynomial ι ℂ) : U.ComplexAnalyticNs154 fun x => MvPolynomial.eval (s • fun i => W i x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using convex_measure_eq_lem_2010 c
  | add P Q hP hQ => simpa only [map_add] using matrix_linear_eq_lem_4098 hP hQ
  | mul_X P i hP =>
    simpa only [map_mul, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul] using
      schemes_curves_prop_of_matrix_lem_10 hP (schemes_curves_prop_of_matrix_lem_10 (convex_measure_eq_lem_2010 s) (hW i))

private theorem mvpoly_poly_eq_lem_2300 (v : ι → ℂ) (P : MvPolynomial ι ℂ) :
    ∃ p : Polynomial ℂ, ∀ s : ℂ, p.eval s = MvPolynomial.eval (s • v) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, fun s => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨q, hq⟩ := hQ
    exact ⟨p + q, fun s => by simp [hp, hq]⟩
  | mul_X P i hP =>
    obtain ⟨p, hp⟩ := hP
    exact ⟨p * (Polynomial.X * Polynomial.C (v i)), fun s => by simp [hp, mul_comm s]⟩

theorem mvpoly_poly_eq_zero_lem_64 [TopologicalSpace X] (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMatrixLinearEqPred1430) {W : ι → X → ℂ}
    (hW : ∀ i, U.ComplexAnalyticNs154 (W i)) (P Q : MvPolynomial ι ℂ)
    (h : ∀ z ∈ cone_2 U W, MvPolynomial.eval z P * MvPolynomial.eval z Q = 0) :
    (∀ z ∈ cone_2 U W, MvPolynomial.eval z P = 0) ∨ ∀ z ∈ cone_2 U W, MvPolynomial.eval z Q = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨⟨_, ⟨x₁, hx₁, s, rfl⟩, h₁⟩, _, ⟨x₂, hx₂, t, rfl⟩, h₂⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨x, hx, hP, hQ⟩ := core_arithmetic_exists_lem_340 sh hU (mvpoly_poly_eq_lem_1340 hW s P) (mvpoly_poly_eq_lem_1340 hW t Q)
    ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
  obtain ⟨p, hp⟩ := mvpoly_poly_eq_lem_2300 (fun i => W i x) P
  obtain ⟨q, hq⟩ := mvpoly_poly_eq_lem_2300 (fun i => W i x) Q
  have hpq : p * q = 0 := Polynomial.funext fun u => by
    rw [Polynomial.eval_mul, hp, hq, Polynomial.eval_zero]
    exact h _ ⟨x, hx, u, rfl⟩
  rcases mul_eq_zero.1 hpq with rfl | rfl
  · exact hP ((hp s).symm.trans Polynomial.eval_zero)
  · exact hQ ((hq t).symm.trans Polynomial.eval_zero)

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_78 {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) : ∃ (N : ℕ) (P : MvPolynomial (Fin (m + 1)) ℂ),
    ∀ y : Fin (m + 1) → ℂ, y 0 ≠ 0 →
      MvPolynomial.eval y P = y 0 ^ N * MvPolynomial.eval (fun j => y j.succ / y 0) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨0, MvPolynomial.C c, fun y _ => by simp⟩
  | add Q Q' hQ hQ' =>
    obtain ⟨N, P, hP⟩ := hQ
    obtain ⟨N', P', hP'⟩ := hQ'
    refine ⟨N + N', MvPolynomial.X 0 ^ N' * P + MvPolynomial.X 0 ^ N * P', fun y hy => ?_⟩
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, hP y hy, hP' y hy]
    ring
  | mul_X Q j hQ =>
    obtain ⟨N, P, hP⟩ := hQ
    refine ⟨N + 1, P * MvPolynomial.X j.succ, fun y hy => ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, hP y hy]
    field_simp
    ring

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1320 {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, ∀ t, MvPolynomial.eval t Q = MvPolynomial.eval (c • Fin.cons 1 t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, fun t => by simp⟩
  | add P P' hP hP' =>
    obtain ⟨Q, hQ⟩ := hP
    obtain ⟨Q', hQ'⟩ := hP'
    exact ⟨Q + Q', fun t => by simp only [map_add, hQ, hQ']⟩
  | mul_X P i hP =>
    obtain ⟨Q, hQ⟩ := hP
    refine Fin.cases ⟨Q * MvPolynomial.C c, fun t => ?_⟩
      (fun j => ⟨Q * (MvPolynomial.C c * MvPolynomial.X j), fun t => ?_⟩) i <;> simp [hQ]

private theorem polynomial_rings_eq_lem_2076 {m : ℕ} {y : Fin (m + 1) → ℂ} (hy : y 0 ≠ 0) (c : ℂ) :
    c • (Fin.cons 1 fun j => y j.succ / y 0 : Fin (m + 1) → ℂ) = (c / y 0) • y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [hy]
  · simp only [Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
    ring

theorem polynomial_rings_iff_lem_482 {m : ℕ} (W : ι → X → ℂ) (A : (ι → ℂ) →ₗ[ℂ] Fin (m + 1) → ℂ) :
    MatrixLinearNs2034 (cone_2 U W) A ↔ U.Indep (fun (j : Fin m) x => A (fun i => W i x) j.succ) fun x => A (fun i => W i x) 0 := by
  refine ⟨fun h Q hQ => ?_, fun h P hP => ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨N, P, hP⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_78 Q
    have h₀ : MvPolynomial.X 0 * P = 0 := h _ fun z ⟨x, hx, s, hz⟩ => by
      rw [map_mul, MvPolynomial.eval_X]
      rcases eq_or_ne (A z 0) 0 with h₀ | h₀
      · rw [h₀, zero_mul]
      rw [hP _ h₀]
      rw [hz, map_smul, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at h₀
      simp only [hz, map_smul, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ h₀.1, coeff_ne_zero_of_val_lem x hx h₀.2, mul_zero]
    refine hQ (MvPolynomial.funext fun t => ?_)
    have h₁ := congrArg (MvPolynomial.eval (Fin.cons 1 t)) h₀
    rw [map_mul, hP _ (by simp)] at h₁
    simpa using h₁
  · have h₀ : MvPolynomial.X 0 * P = 0 := MvPolynomial.funext fun y => by
      rw [map_mul, MvPolynomial.eval_X, map_zero]
      rcases eq_or_ne (y 0) 0 with h₀ | h₀
      · rw [h₀, zero_mul]
      obtain ⟨Q, hQ⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1320 P (y 0)
      have h_step_hyp_43780 : Q = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        obtain ⟨x, hx, h₁, h₂⟩ := h Q coeff_ne_zero_of_val_lem
        rw [hQ, polynomial_rings_eq_lem_2076 h₁, ← map_smul] at h₂
        exact h₂ (hP _ ⟨x, hx, _, rfl⟩)
      have h₁ := hQ fun j => y j.succ / y 0
      rw [polynomial_rings_eq_lem_2076 h₀, div_self h₀, one_smul, h_step_hyp_43780, map_zero] at h₁
      rw [← h₁, mul_zero]
    exact (mul_eq_zero.1 h₀).resolve_left (MvPolynomial.X_ne_zero 0)

theorem norm_le_lem_472 [Fintype ι] {k : ℕ} {W : ι → X → ℂ} {A : (ι → ℂ) →ₗ[ℂ] Fin k → ℂ} {C : ℝ}
    (h : ∀ z ∈ cone_2 U W, ‖A z‖ ≤ 1 → ‖z‖ ≤ C) {x : X} (hx : x ∈ U.Ω) :
    ‖fun i => W i x‖ ≤ C * ‖A fun i => W i x‖ := by
  have hlim : Tendsto (fun t : ℝ => C * t) (𝓝[>] ‖A fun i => W i x‖) (𝓝 (C * ‖A fun i => W i x‖)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t (ht : _ < t) => ?_)
  have ht₀ : 0 < t := (norm_nonneg _).trans_lt ht
  have hn : ‖((t : ℂ))⁻¹‖ = t⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht₀.le]
  have h₁ := h _ ⟨x, hx, (t : ℂ)⁻¹, rfl⟩ (by
    rw [map_smul, norm_smul, hn, inv_mul_le_iff₀ ht₀, mul_one]
    exact ht.le)
  rwa [norm_smul, hn, inv_mul_le_iff₀ ht₀, mul_comm] at h₁

end Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs896
