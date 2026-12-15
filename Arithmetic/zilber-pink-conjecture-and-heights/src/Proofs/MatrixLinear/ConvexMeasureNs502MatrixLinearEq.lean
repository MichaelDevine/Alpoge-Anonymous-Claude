import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730
import Proofs.PolynomialRings.ConvexMeasureNs502PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs888ExpNormLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I.ConvexMeasureNs502

open MvPolynomial Filter Topology
open scoped MatrixGroups

noncomputable section

theorem matrix_linear_eq_lem_9042 (g : SL(2, ℤ)) :
    (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem matrix_linear_ne_zero_lem_562 (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have core_arithmetic_eq_of_has_deriv_lem : ((g 1 0 : ℤ) : ℝ) * z.im = 0 := by
    have h2 := congrArg Complex.im h
    simpa using h2
  have hc : (g 1 0 : ℂ) = 0 := by
    rcases mul_eq_zero.1 core_arithmetic_eq_of_has_deriv_lem with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  have hd : (g 1 1 : ℂ) = 0 := by
    rw [hc, zero_mul, zero_add] at h
    exact h
  have h3 := matrix_linear_eq_lem_9042 g
  rw [hc, hd] at h3
  simp at h3

theorem diff_eq_of_mvpoly_poly_lem_22 {n : ℕ} {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ => eval (fun k : S0 => z k) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have h_eq_hyp_9734 : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p + q)) =
        fun z => eval (fun k : S0 => z k) p + eval (fun k : S0 => z k) q := by
      funext z; simp
    rw [h_eq_hyp_9734]
    exact hp.add hq
  | mul_X p k hp =>
    have h_eq_hyp_9734 : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p * X k)) =
        fun z => eval (fun k : S0 => z k) p * z k := by
      funext z; simp
    rw [h_eq_hyp_9734]
    exact hp.mul (differentiable_apply (k : Fin n))

theorem matrix_linear_iff_of_mvpoly_poly_lem_10 {n : ℕ} {α0 : PolynomialRingsNs360.ArtinGaloisNs1844 n} {α : ℂ → Fin n → ℂ} (hg : PolynomialRingsNs360.I.CoreArithmeticNs3170 α0 α)
    {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    (∀ u ∈ PolynomialRingsNs360.MatrixLinearNs4, eval (fun k : S0 => α u k) Q = 0) ↔ Q ∈ PolynomialRingsNs360.I.IsMvpolyPolyAbsEqZeroPred6 α0 S0 :=
  hg _ (diff_eq_of_mvpoly_poly_lem_22 Q).differentiableOn

theorem matrix_linear_ne_zero_of_mvpoly_poly_lem_26 {σ : Type} (Nf CoreArithmeticNs2824 : σ → Polynomial ℂ) (Q : MvPolynomial σ ℂ) :
    ∃ P E : Polynomial ℂ, ∀ s : ℂ, (∀ k, (CoreArithmeticNs2824 k).eval s ≠ 0) →
      E.eval s ≠ 0 ∧ eval (fun k => (Nf k).eval s / (CoreArithmeticNs2824 k).eval s) Q * E.eval s = P.eval s := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 1, fun s _ => ⟨by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨PolynomialRingsNs244, CoreArithmeticNs3744, h1⟩ := hp
    obtain ⟨BinaryPolynomial, E2, h2⟩ := hq
    refine ⟨PolynomialRingsNs244 * E2 + BinaryPolynomial * CoreArithmeticNs3744, CoreArithmeticNs3744 * E2, fun s hs => ?_⟩
    obtain ⟨e1, f1⟩ := h1 s hs
    obtain ⟨e2, f2⟩ := h2 s hs
    refine ⟨by simp [e1, e2], ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, ← f1, ← f2]
    ring
  | mul_X p k hp =>
    obtain ⟨P, E, h⟩ := hp
    refine ⟨P * Nf k, E * CoreArithmeticNs2824 k, fun s hs => ?_⟩
    obtain ⟨e, f⟩ := h s hs
    refine ⟨by simp [e, hs k], ?_⟩
    simp only [map_mul, eval_X, Polynomial.eval_mul, ← f]
    field_simp
    rw [mul_div_assoc, div_self (hs k), mul_one]

theorem mvpoly_poly_has_deriv_eq_lem {σ : Type} (w : σ → MvPolynomial σ ℂ) (x : ℂ → σ → ℂ) (v : σ → ℂ)
    (s0 : ℂ) (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) s0)
    (hw : ∀ k, eval (x s0) (w k) = v k) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (eval (x s0) (MvPolynomial.mkDerivation ℂ w Q)) s0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.derivation_C] using hasDerivAt_const s0 a
  | add p q hp hq =>
    have h_eq_hyp_9734 : (fun s => eval (x s) (p + q)) = fun s => eval (x s) p + eval (x s) q := by
      funext s; simp
    rw [h_eq_hyp_9734]
    exact (hp.add hq).congr_deriv (by simp [map_add])
  | mul_X p k hp =>
    have h_eq_hyp_9734 : (fun s => eval (x s) (p * X k)) = fun s => eval (x s) p * x s k := by
      funext s; simp
    rw [h_eq_hyp_9734]
    refine (hp.mul (hx k)).congr_deriv ?_
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X]
    simp only [map_mul, eval_X, smul_eq_mul, map_add, hw k]
    ring

theorem matrix_linear_eq_lem_4478 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (u : ℂ) (k : Fin n) (m : ℕ) :
    P.β (u + m) k = P.β u k + (m : ℂ) * (P.e k : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := PolynomialRingsNs360.ArtinGaloisNs1844.artin_galois_eq_lem_1792 P (u + m) k
    push_cast
    rw [← add_assoc, h, ih]
    ring

end

end PolynomialRingsNs360.I.ConvexMeasureNs502

namespace PolynomialRingsNs360.I

open MvPolynomial Filter Topology
open scoped MatrixGroups

theorem matrix_linear_eq_lem_7050 : PolynomialRingsNs360.I.IsMatrixLinearMemPred10 := by
  intro n X γ P h_step_hyp_13870 h_step_hyp_58940 Q hQ
  have hQa := (ConvexMeasureNs502.matrix_linear_iff_of_mvpoly_poly_lem_10 h_step_hyp_58940 Q).2 hQ
  apply (ConvexMeasureNs502.matrix_linear_iff_of_mvpoly_poly_lem_10 h_step_hyp_58940 _).1
  intro u hu
  have h_step_hyp_61528 : ∀ k : Fin n, 0 < (P.β u k).im := fun k => PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu k
  let Nf : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 0 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 0 1 : ℤ) : ℂ)
  let CoreArithmeticNs2824 : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 1 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 1 1 : ℤ) : ℂ)
  have hN : ∀ k s, (Nf k).eval s = (γ k 0 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 0 1 : ℂ) := by
    intro k s; simp [Nf]
  have hD : ∀ k s, (CoreArithmeticNs2824 k).eval s = (γ k 1 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 1 1 : ℂ) := by
    intro k s; simp [CoreArithmeticNs2824]
  have h_finrank_ne_zero_hyp_2 : ∀ (m : ℕ) k, (CoreArithmeticNs2824 k).eval (m : ℂ) ≠ 0 := by
    intro m k
    rw [hD]
    apply ConvexMeasureNs502.matrix_linear_ne_zero_lem_562
    simpa using h_step_hyp_61528 k
  obtain ⟨MatrixLinearNs2128, E, h_ne_zero_hyp_1314⟩ := ConvexMeasureNs502.matrix_linear_ne_zero_of_mvpoly_poly_lem_26 Nf CoreArithmeticNs2824 Q
  have h_step_hyp_1450 : ∀ m : ℕ, MatrixLinearNs2128.eval (m : ℂ) = 0 := by
    intro m
    have hum : u + m ∈ PolynomialRingsNs360.MatrixLinearNs4 := by
      have hu' : 0 < u.im := hu
      show 0 < (u + m).im
      simpa using hu'
    have h0 := hQa (u + m) hum
    obtain ⟨_, h1⟩ := h_ne_zero_hyp_1314 m (h_finrank_ne_zero_hyp_2 m)
    rw [← h1]
    have h_eq_hyp_9734 : (fun k : X.S0 => (Nf k).eval (m : ℂ) / (CoreArithmeticNs2824 k).eval (m : ℂ)) =
        fun k : X.S0 => PolynomialRingsNs360.I.matrixLinearDef_112 γ P (u + m) k := by
      funext k
      simp only [PolynomialRingsNs360.I.matrixLinearDef_112, PolynomialRingsNs360.arithmeticAction, PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20, ConvexMeasureNs502.matrix_linear_eq_lem_4478, hN, hD]
    rw [h_eq_hyp_9734, h0, zero_mul]
  have hP0 : MatrixLinearNs2128 = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective
    intro m
    exact h_step_hyp_1450 m
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ k, (CoreArithmeticNs2824 k).eval s ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    exact (Polynomial.continuous (CoreArithmeticNs2824 k)).continuousAt.eventually_ne (by simpa using h_finrank_ne_zero_hyp_2 0 k)
  let x : ℂ → X.S0 → ℂ := fun s k => (Nf k).eval s / (CoreArithmeticNs2824 k).eval s
  have core_arithmetic_eq_zero_lem_46 : (fun s => eval (x s) Q) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs
    obtain ⟨hE, h1⟩ := h_ne_zero_hyp_1314 s hs
    rw [hP0, Polynomial.eval_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hE
  let v : X.S0 → ℂ := fun k => (P.e k : ℂ) / ((γ k 1 0 : ℂ) * P.β u k + (γ k 1 1 : ℂ)) ^ 2
  have hx : ∀ k, HasDerivAt (fun s => x s k) (v k) 0 := by
    intro k
    have hD0 := h_finrank_ne_zero_hyp_2 0 k
    have h := (Polynomial.hasDerivAt (Nf k) 0).div (Polynomial.hasDerivAt (CoreArithmeticNs2824 k) 0) (by simpa using hD0)
    refine h.congr_deriv ?_
    have diff_det_eq_of_matrix_lem_6 := ConvexMeasureNs502.matrix_linear_eq_lem_9042 (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [v, Nf, CoreArithmeticNs2824, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, zero_mul, add_zero, zero_add, one_mul]
    field_simp
    linear_combination (P.e k : ℂ) * diff_det_eq_of_matrix_lem_6
  have hw : ∀ k, eval (x 0) (PolynomialRingsNs360.I.mvpolyPolyDef_1004 (PolynomialRingsNs360.I.matrixLinearDef_296 γ P X.S0 k) k) = v k := by
    intro k
    have hD0 := h_finrank_ne_zero_hyp_2 0 k
    have diff_det_eq_of_matrix_lem_6 := ConvexMeasureNs502.matrix_linear_eq_lem_9042 (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [x, v, hN, hD, PolynomialRingsNs360.I.mvpolyPolyDef_1004, PolynomialRingsNs360.I.matrixLinearDef_296, PolynomialRingsNs360.I.cont_measurable_norm_eq_lem, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, add_zero]
    push_cast
    field_simp
    linear_combination (P.e k : ℂ) * ((γ k 0 0 : ℂ) * (γ k 1 1 : ℂ) - (γ k 0 1 : ℂ) * (γ k 1 0 : ℂ) + 1) * diff_det_eq_of_matrix_lem_6
  have diff_deriv_eq_lem_12 := ConvexMeasureNs502.mvpoly_poly_has_deriv_eq_lem _ x v 0 hx hw Q
  have h_step_hyp_49946 : HasDerivAt (fun s => eval (x s) Q) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq core_arithmetic_eq_zero_lem_46
  have zmodDef_48 := diff_deriv_eq_lem_12.unique h_step_hyp_49946
  have hx0 : x 0 = fun k : X.S0 => PolynomialRingsNs360.I.matrixLinearDef_112 γ P u k := by
    funext k
    simp [x, hN, hD, PolynomialRingsNs360.I.matrixLinearDef_112, PolynomialRingsNs360.arithmeticAction, PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20]
  rw [hx0] at zmodDef_48
  exact zmodDef_48

end PolynomialRingsNs360.I
