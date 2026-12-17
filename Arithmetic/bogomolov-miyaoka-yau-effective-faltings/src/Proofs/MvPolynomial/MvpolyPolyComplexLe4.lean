import Proofs.MvPolynomial.MvpolyPolyComplex15
import Proofs.Measure.MeasureIntegralMvpoly14
import Proofs.Measure.MeasureComplexDeriv5

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs672
open AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {B : Type} [TopologicalSpace B] {U : aux_sym_2191 B 1} {m : ℕ} {E : Fin (m + 1) → B → ℂ}

omit [TopologicalSpace B] in
private theorem mvpoly_norm_le_lem_6 {a e : ℕ} {C : ℝ} (hC : 0 < C) {ξ : AuxStruct22 2} {x : B} (hx : U.p x = aux_sym_363 ξ)
    (h : ∀ i, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖E i x‖ ≤ C * (1 + aux_sym_1914 (U.p x)) ^ e) :
    ‖MvPolynomial.eval (aux_sym_363 ξ) U.Δ ^ a * ∑ i, E i x * ξ 1 ^ (i : ℕ)‖ ≤ (m + 1) * C * (1 + aux_sym_1914 ξ) ^ (e + m) := by
  have h0 := aux_le_lem_1620 ξ
  have h1 : ‖ξ 1‖ ≤ 1 + aux_sym_1914 ξ := by nlinarith [norm_le_of_complex_lem_167 ξ 1, sq_nonneg (‖ξ 1‖ - 1)]
  have h2 := aux_le_lem_1223 ξ
  have h3 := aux_sym_6697 (aux_sym_363 ξ)
  rw [hx] at h
  rw [Finset.mul_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => C * (1 + aux_sym_1914 ξ) ^ (e + m)) fun i _ => ?_).trans_eq (by simp [mul_assoc])
  rw [← mul_assoc, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, ← mul_assoc]
  refine mul_le_mul ((h i).trans (by gcongr)) ?_ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans (pow_le_pow_right₀ h0 (Nat.le_of_lt_succ i.2))

theorem aux_lem_26260 (l : AuxNs263) (hU : U.mvpolyEvalDef_9) (hE : ∀ i, U.AuxNs3221 (E i)) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, ∀ ξ : AuxStruct22 2, MvPolynomial.eval (aux_sym_363 ξ) U.Δ ≠ 0 →
      (MvPolynomial.eval ξ Q ≠ 0 ↔ ∀ x ∈ U.aux_sym_124 (aux_sym_363 ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0) := by
  obtain ⟨a, C, hC, hb⟩ := mvpoly_norm_le_of_complex_lem_6 hE
  have hbase : Differentiable ℂ aux_sym_363 := fun ξ => (complex_analytic_lem_93 ξ).differentiableAt
  obtain ⟨Q, -, hQ⟩ := aux_lem_25110 l.aux_sym_6007 (aux_lem_29726 l.aux_sym_6007 l.aux_sym_4003) l.aux_sym_4003 2
    ((a * (U.Δ.totalDegree + 1) + m) * 2 * U.aux_sym_377) (MvPolynomial.rename (fun _ => 0) U.Δ)
    (fun ξ => ∏ᶠ x ∈ U.aux_sym_124 (aux_sym_363 ξ), MvPolynomial.eval (aux_sym_363 ξ) U.Δ ^ a * ∑ i, E i x * ξ 1 ^ (i : ℕ))
    ((((m + 1) * C) ^ 2) ^ U.aux_sym_377)
    (fun h => hU.1 (MvPolynomial.rename_injective _ (fun _ _ _ => Subsingleton.elim _ _) (h.trans (map_zero _).symm)))
    (by
      intro ξ hξ
      obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_dist_ne_zero_lem_2 l.aux_sym_8886 hU ((mvpoly_eval_eq_of_complex_lem_18 ξ _).symm.trans_ne hξ)
      have : DifferentiableAt ℂ
          (fun ζ => ∏ j, MvPolynomial.eval (aux_sym_363 ζ) U.Δ ^ a * ∑ i, E i (σ j (aux_sym_363 ζ)) * ζ 1 ^ (i : ℕ)) ξ := by
        refine (HasFDerivAt.finsetProd fun j _ => DifferentiableAt.hasFDerivAt ?_).differentiableAt
        refine ((((complex_deriv_of_mvpoly_lem_6 U.Δ).comp hbase) ξ).pow a).mul (DifferentiableAt.fun_sum fun i _ => ?_)
        exact ((((hE i).1 _ _ (h1 j)).differentiableAt (ball_mem_nhds _ hr)).comp ξ (hbase ξ)).mul
          ((differentiableAt_apply (𝕜 := ℂ) 1 ξ).pow _)
      refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [continuous_lem_19.continuousAt.eventually (ball_mem_nhds _ hr)] with ζ hζ
        using prod_eq_lem_154 (h2 _ hζ) _)
    (by
      intro ξ hξ
      obtain ⟨r, hr, σ, -, h1, h2⟩ := mvpoly_dist_ne_zero_lem_2 l.aux_sym_8886 hU (mvpoly_eval_eq_of_complex_lem_18 ξ _ ▸ hξ)
      have hm := mem_ball_self (x := aux_sym_363 ξ) hr
      have h0 := lt_of_complex_lem_25 ξ
      rw [prod_eq_lem_154 (h2 _ hm), norm_prod, ← Finset.prod_pow, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => pow_le_pow_left₀ (norm_nonneg _)
        (mvpoly_norm_le_lem_6 hC ((h1 j).2.2 _ hm).2 fun i => hb i _ ((h1 j).2.2 _ hm).1) 2).trans_eq (by simp))
  refine ⟨Q, fun ξ hξ => ?_⟩
  obtain ⟨r, hr, σ, -, -, h2⟩ := mvpoly_dist_ne_zero_lem_2 l.aux_sym_8886 hU hξ
  have hσ := h2 _ (mem_ball_self hr)
  rw [← hQ ξ (by rwa [mvpoly_eval_eq_of_complex_lem_18]), prod_eq_lem_154 hσ, Finset.prod_ne_zero_iff, ← hσ.image_eq]
  simp only [Finset.mem_univ, image_univ, forall_mem_range, mul_ne_zero_iff, pow_ne_zero a hξ, ne_eq, forall_const,
    not_false_eq_true, true_and]

theorem complex_sum_ne_zero_lem (hU : U.mvpolyEvalDef_9) (hE : ∀ x ∈ U.Ω, ∃ i, E i x ≠ 0) (v : AuxStruct22 1) :
    ∃ t : ℂ, ∀ x ∈ U.aux_sym_124 v, ∑ i, E i x * t ^ (i : ℕ) ≠ 0 := by
  have hfin : (⋃ x ∈ U.aux_sym_124 v, {t : ℂ | ∑ i, E i x * t ^ (i : ℕ) = 0}).Finite := by
    refine (hU.2.2.2 v).biUnion fun x hx => ?_
    obtain ⟨j, hj⟩ := hE x hx.1
    have aux_sym_8036 : (∑ i, C (E i x) * X ^ (i : ℕ) : ℂ[X]) ≠ 0 := fun h => hj (by
      simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using congrArg (coeff · j) h)
    refine (finite_setOfPred_isRoot aux_sym_8036).subset fun t ht => ?_
    simpa [eval_finsetSum] using ht
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  exact ⟨t, fun x hx h => ht (mem_iUnion₂.2 ⟨x, hx, h⟩)⟩

theorem aeval_ne_zero_lem_27 {Δ : MvPolynomial (Fin 2) ℂ} {a t : ℂ} (h : MvPolynomial.eval ![a, t] Δ ≠ 0) :
    MvPolynomial.aeval ![MvPolynomial.C a, MvPolynomial.X (0 : Fin 1)] Δ ≠ 0 := fun h0 => h (by
  have := MvPolynomial.comp_aeval_apply ![MvPolynomial.C a, MvPolynomial.X (0 : Fin 1)]
    (MvPolynomial.aeval fun _ => t) Δ
  rw [h0, map_zero, MvPolynomial.aeval_eq_eval] at this
  refine Eq.trans (congrArg (MvPolynomial.eval · Δ) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) this.symm <;> simp)

end aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs672
