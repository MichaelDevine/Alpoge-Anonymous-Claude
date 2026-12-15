import Proofs.LinearRecurrence.PolynomialRingsNs190ArtinGaloisStruct12
import Proofs.PolynomialRings.MatrixLinearNs116PolynomialRingsEqPart5
import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureFrequently

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2.PolynomialRingsNs190
open MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

variable {B : Type} [TopologicalSpace B] {U : MatrixLinearNs626 B 1} {m : ℕ} {E : Fin (m + 1) → B → ℂ}

omit [TopologicalSpace B] in
private theorem mvpoly_poly_norm_le_lem_6 {a e : ℕ} {C : ℝ} (hC : 0 < C) {ξ : Space2 2} {x : B} (hx : U.p x = ArtinGaloisStruct12 ξ)
    (h : ∀ i, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖E i x‖ ≤ C * (1 + matrixNormSumDef (U.p x)) ^ e) :
    ‖MvPolynomial.eval (ArtinGaloisStruct12 ξ) U.Δ ^ a * ∑ i, E i x * ξ 1 ^ (i : ℕ)‖ ≤ (m + 1) * C * (1 + matrixNormSumDef ξ) ^ (e + m) := by
  have h0 := norm_le_lem_202 ξ
  have h1 : ‖ξ 1‖ ≤ 1 + matrixNormSumDef ξ := by nlinarith [norm_le_lem_1092 ξ 1, sq_nonneg (‖ξ 1‖ - 1)]
  have h2 := linear_recurrence_le_lem_12 ξ
  have h3 := polynomial_rings_le_lem_1180 (ArtinGaloisStruct12 ξ)
  rw [hx] at h
  rw [Finset.mul_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => C * (1 + matrixNormSumDef ξ) ^ (e + m)) fun i _ => ?_).trans_eq (by simp [mul_assoc])
  rw [← mul_assoc, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, ← mul_assoc]
  refine mul_le_mul ((h i).trans (by gcongr)) ?_ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans (pow_le_pow_right₀ h0 (Nat.le_of_lt_succ i.2))

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 (l : CoreArithmeticNs134) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hE : ∀ i, U.MatrixLinearNs1264 (E i)) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, ∀ ξ : Space2 2, MvPolynomial.eval (ArtinGaloisStruct12 ξ) U.Δ ≠ 0 →
      (MvPolynomial.eval ξ Q ≠ 0 ↔ ∀ x ∈ U.abs_le_lem_6 (ArtinGaloisStruct12 ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0) := by
  obtain ⟨a, C, hC, hb⟩ := mvpoly_poly_tot_deg_exists_lem_26 hE
  have hbase : Differentiable ℂ ArtinGaloisStruct12 := fun ξ => (cont_eq_lem_260 ξ).differentiableAt
  obtain ⟨Q, -, hQ⟩ := polynomial_rings_eq_lem_5604 l.core_arithmetic_eq_lem_13762 (convex_measure_frequently_lem l.core_arithmetic_eq_lem_13762 l.val_fld_2378) l.val_fld_2378 2
    ((a * (U.Δ.totalDegree + 1) + m) * 2 * U.deg_ne_lem) (MvPolynomial.rename (fun _ => 0) U.Δ)
    (fun ξ => ∏ᶠ x ∈ U.abs_le_lem_6 (ArtinGaloisStruct12 ξ), MvPolynomial.eval (ArtinGaloisStruct12 ξ) U.Δ ^ a * ∑ i, E i x * ξ 1 ^ (i : ℕ))
    ((((m + 1) * C) ^ 2) ^ U.deg_ne_lem)
    (fun h => hU.1 (MvPolynomial.rename_injective _ (fun _ _ _ => Subsingleton.elim _ _) (h.trans (map_zero _).symm)))
    (by
      intro ξ hξ
      obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_poly_ne_zero_lem_212 l.deriv_sum_eq_of_analytic_lem hU ((mvpoly_poly_eq_lem_2110 ξ _).symm.trans_ne hξ)
      have : DifferentiableAt ℂ
          (fun ζ => ∏ j, MvPolynomial.eval (ArtinGaloisStruct12 ζ) U.Δ ^ a * ∑ i, E i (σ j (ArtinGaloisStruct12 ζ)) * ζ 1 ^ (i : ℕ)) ξ := by
        refine (HasFDerivAt.finsetProd fun j _ => DifferentiableAt.hasFDerivAt ?_).differentiableAt
        refine ((((mvpoly_poly_eq_lem_712 U.Δ).comp hbase) ξ).pow a).mul (DifferentiableAt.fun_sum fun i _ => ?_)
        exact ((((hE i).1 _ _ (h1 j)).differentiableAt (ball_mem_nhds _ hr)).comp ξ (hbase ξ)).mul
          ((differentiableAt_apply (𝕜 := ℂ) 1 ξ).pow _)
      refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [mvpoly_poly_cont_eq_lem_2.continuousAt.eventually (ball_mem_nhds _ hr)] with ζ hζ
        using prod_mem_lem_366 (h2 _ hζ) _)
    (by
      intro ξ hξ
      obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_poly_ne_zero_lem_212 l.deriv_sum_eq_of_analytic_lem hU (mvpoly_poly_eq_lem_2110 ξ _ ▸ hξ)
      have hm := mem_ball_self (x := ArtinGaloisStruct12 ξ) hr
      have h0 := cont_lt_lem_10 ξ
      rw [prod_mem_lem_366 (h2 _ hm), norm_prod, ← Finset.prod_pow, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => pow_le_pow_left₀ (norm_nonneg _)
        (mvpoly_poly_norm_le_lem_6 hC ((h1 j).2.2 _ hm).2 fun i => hb i _ ((h1 j).2.2 _ hm).1) 2).trans_eq (by simp))
  refine ⟨Q, fun ξ hξ => ?_⟩
  obtain ⟨r, hr, σ, -, -, h2⟩ := mvpoly_poly_ne_zero_lem_212 l.deriv_sum_eq_of_analytic_lem hU hξ
  have hσ := h2 _ (mem_ball_self hr)
  rw [← hQ ξ (by rwa [mvpoly_poly_eq_lem_2110]), prod_mem_lem_366 hσ, Finset.prod_ne_zero_iff, ← hσ.image_eq]
  simp only [Finset.mem_univ, image_univ, forall_mem_range, mul_ne_zero_iff, pow_ne_zero a hξ, ne_eq, forall_const,
    not_false_eq_true, true_and]

theorem sum_ne_zero_lem_4 (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hE : ∀ x ∈ U.Ω, ∃ i, E i x ≠ 0) (v : Space2 1) :
    ∃ t : ℂ, ∀ x ∈ U.abs_le_lem_6 v, ∑ i, E i x * t ^ (i : ℕ) ≠ 0 := by
  have hfin : (⋃ x ∈ U.abs_le_lem_6 v, {t : ℂ | ∑ i, E i x * t ^ (i : ℕ) = 0}).Finite := by
    refine (hU.2.2.2 v).biUnion fun x hx => ?_
    obtain ⟨j, hj⟩ := hE x hx.1
    have coeff_ne_zero_of_val_lem : (∑ i, C (E i x) * X ^ (i : ℕ) : ℂ[X]) ≠ 0 := fun h => hj (by
      simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using congrArg (coeff · j) h)
    refine (finite_setOfPred_isRoot coeff_ne_zero_of_val_lem).subset fun t ht => ?_
    simpa [eval_finsetSum] using ht
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  exact ⟨t, fun x hx h => ht (mem_iUnion₂.2 ⟨x, hx, h⟩)⟩

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {Δ : MvPolynomial (Fin 2) ℂ} {a t : ℂ} (h : MvPolynomial.eval ![a, t] Δ ≠ 0) :
    MvPolynomial.aeval ![MvPolynomial.C a, MvPolynomial.X (0 : Fin 1)] Δ ≠ 0 := fun h0 => h (by
  have := MvPolynomial.comp_aeval_apply ![MvPolynomial.C a, MvPolynomial.X (0 : Fin 1)]
    (MvPolynomial.aeval fun _ => t) Δ
  rw [h0, map_zero, MvPolynomial.aeval_eq_eval] at this
  refine Eq.trans (congrArg (MvPolynomial.eval · Δ) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) this.symm <;> simp)

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2.PolynomialRingsNs190
