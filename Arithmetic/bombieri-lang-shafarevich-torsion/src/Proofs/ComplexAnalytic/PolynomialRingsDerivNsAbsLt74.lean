import Mathlib
import Proofs.PolynomialRings.EMvpolyPoly906
import Proofs.ComplexAnalytic.CoreArithmeticNs888AbsSumLe
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn
import Proofs.MatrixLinear.MatrixLinearNs2352PolyDiscrCoeff
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.E.PolynomialRingsDerivNs

open Metric

noncomputable section

theorem abs_lt_lem_74 : IsOpen MatrixLinearNs4 := isOpen_lt continuous_const Complex.continuous_im

theorem complex_analytic_eq_lem_296 : IsPreconnected MatrixLinearNs4 := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem complex_analytic_lt_lem_46 : Complex.I ∈ MatrixLinearNs4 := by
  show (0 : ℝ) < Complex.I.im
  simp

theorem complex_analytic_eq_lem_672 {n : ℕ} (P : ArtinGaloisNs1844 n) : Indep P ∅ := by
  intro Q hQ
  have : IsEmpty (↥(∅ : Finset (Fin n))) := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  have h0 := hQ Complex.I complex_analytic_lt_lem_46
  rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
  rw [MvPolynomial.eval_C] at h0
  rw [h0, map_zero]

def IsSuppAbsLePred {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) : MvPolynomial (Fin n) ℂ :=
  Φ.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k)) (MvPolynomial.X i)

theorem mvpoly_poly_eq_lem_700 {n : ℕ} (a : Polynomial ℂ) (k : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X k) a) = a.eval (x k) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m c => simp [Polynomial.eval₂_monomial]

theorem mvpoly_poly_eq_lem_1690 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (IsSuppAbsLePred Φ k i) = Polynomial.evalEval (x k) (x i) Φ := by
  unfold IsSuppAbsLePred
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m a =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, mvpoly_poly_eq_lem_700]

def matrix_linear_prop_of_mvpoly_poly_lem_16 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) K :=
  ∑ m ∈ Ψ.support, MvPolynomial.monomial m (ℓ (Ψ.coeff m))

theorem artin_galois_eq_lem_6328 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) (z : Fin n → K) :
    MvPolynomial.eval z (matrix_linear_prop_of_mvpoly_poly_lem_16 ℓ Ψ) = ℓ (MvPolynomial.eval (toC z) Ψ) := by
  rw [MvPolynomial.eval_eq' (toC z) Ψ]
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have h : (∏ j, toC z j ^ m j) = algebraMap K ℂ (∏ j, z j ^ m j) := by
    simp [toC, map_prod, map_pow]
  have h2 : Ψ.coeff m * algebraMap K ℂ (∏ j, z j ^ m j) = (∏ j, z j ^ m j) • Ψ.coeff m := by
    rw [Algebra.smul_def, mul_comm]
  rw [h, h2, map_smul, smul_eq_mul, mul_comm]

theorem mvpoly_poly_eq_lem_44 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K)
    (F : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (toC y) F = algebraMap K ℂ (MvPolynomial.eval y F) := by
  unfold toC
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

theorem complex_analytic_mem_lem_46 (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Complex.I ∈ Set.range (algebraMap K ℂ) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  have h : (algebraMap K ℂ t) ^ 2 = -1 := by rw [← map_pow, ht, map_neg, map_one]
  have h2 : (algebraMap K ℂ t - Complex.I) * (algebraMap K ℂ t + Complex.I) = 0 := by
    linear_combination h - Complex.I_sq
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨t, sub_eq_zero.1 h3⟩
  · refine ⟨-t, ?_⟩
    rw [map_neg]
    linear_combination -h3

theorem complex_analytic_prop_lem_88 (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Dense (Set.range (algebraMap K ℂ)) := by
  obtain ⟨ι, hι⟩ := complex_analytic_mem_lem_46 K
  let g : ℝ × ℝ → ℂ := fun r => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I
  have hg : Continuous g := by fun_prop
  have hgs : Function.Surjective g := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hq : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hd : DenseRange (g ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := hgs.denseRange.comp hq hg
  apply Dense.mono _ hd
  rintro _ ⟨q, rfl⟩
  refine ⟨(q.1 : K) + (q.2 : K) * ι, ?_⟩
  simp [g, map_add, map_mul, map_ratCast, hι]

theorem complex_analytic_prop_lem_124 {W D : Set ℂ} (hW : IsOpen W) (hinf : W.Infinite) (hD : Dense D) :
    (W ∩ D).Infinite := by
  intro hfin
  rcases (W \ (W ∩ D)).eq_empty_or_nonempty with h | h
  · exact hinf (hfin.subset (Set.sdiff_eq_empty.1 h))
  · obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _ (hW.sdiff hfin.isClosed) h
    exact hx.2 ⟨hx.1, hxD⟩

theorem analytic_subset_lem (hJ1 : PolynomialRingsNs360.P.ConvexMeasureNs1344) (hJ2 : PolynomialRingsNs360.P.CoreArithmeticNs820) : ∀ s ⊆ MatrixLinearNs4, IsOpen s → IsOpen (artinGaloisDef_834 '' s) := by
  have han : AnalyticOnNhd ℂ artinGaloisDef_834 MatrixLinearNs4 := hJ1.1.1.analyticOnNhd abs_lt_lem_74
  rcases han.is_constant_or_isOpen complex_analytic_eq_lem_296 with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := hJ2 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [norm_iff_lem_6, hτ] at this
    simp at this
  · exact h

theorem diff_mem_lem_4 : Differentiable ℂ complexAnalyticDef_42 := fun _ =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I)).cexp)

theorem complex_analytic_eq_lem_786 {n : ℕ} (hJ1 : PolynomialRingsNs360.P.ConvexMeasureNs1344) (hJ2 : PolynomialRingsNs360.P.CoreArithmeticNs820) (C : CoreArithmeticNs2430 n) (P : ArtinGaloisNs1844 n)
    (hP : Over P C) (k : Fin n) (hk : k ∈ C.S) :
    IsOpen ((fun u => artinGaloisDef_834 (P.β u k)) '' MatrixLinearNs4) ∧ ((fun u => artinGaloisDef_834 (P.β u k)) '' MatrixLinearNs4).Infinite := by
  have h1 : DifferentiableOn ℂ (fun u : ℂ => (P.e k : ℂ) * u) MatrixLinearNs4 :=
    (differentiable_id.const_mul _).differentiableOn
  have h2 : DifferentiableOn ℂ (fun u => P.φ k (complexAnalyticDef_42 u)) MatrixLinearNs4 :=
    (P.diff k).comp diff_mem_lem_4.differentiableOn
      (fun _ hu => PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_lt_lem_606 hu)
  have hd : DifferentiableOn ℂ (fun u => P.β u k) MatrixLinearNs4 := h1.add h2
  rcases (hd.analyticOnNhd abs_lt_lem_74).is_constant_or_isOpen complex_analytic_eq_lem_296 with
    ⟨w, hw⟩ | ho
  · exact absurd ⟨w, hw⟩ (hP.2.2 k hk)
  have hV : IsOpen ((fun u => P.β u k) '' MatrixLinearNs4) := ho MatrixLinearNs4 subset_rfl abs_lt_lem_74
  have hVs : (fun u => P.β u k) '' MatrixLinearNs4 ⊆ MatrixLinearNs4 := by
    rintro _ ⟨u, hu, rfl⟩
    exact PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu k
  have hVn : ((fun u => P.β u k) '' MatrixLinearNs4).Nonempty := ⟨_, Complex.I, complex_analytic_lt_lem_46, rfl⟩
  have heq : (fun u => artinGaloisDef_834 (P.β u k)) '' MatrixLinearNs4 = artinGaloisDef_834 '' ((fun u => P.β u k) '' MatrixLinearNs4) :=
    (Set.image_image artinGaloisDef_834 (fun u => P.β u k) MatrixLinearNs4).symm
  rw [heq]
  exact ⟨analytic_subset_lem hJ1 hJ2 _ hVs hV, PolynomialRingsNs360.P.CoreArithmeticNs888.complex_analytic_prop_lem_30 hJ1 hV hVs hVn⟩

theorem matrix_linear_prop_of_matrix_lem {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ] {n : ℕ}
    (h_step_hyp_146 : PolynomialRingsNs360.I.MatrixLinearNs1428) (h_step_hyp_39536 : PolynomialRingsNs360.J.IsPolyIffPred) (h_step_hyp_60476 : PolynomialRingsNs360.J.IsMatrixDetMemPred4) (hJ1 : PolynomialRingsNs360.P.ConvexMeasureNs1344) (hJ2 : PolynomialRingsNs360.P.CoreArithmeticNs820)
    (h_step_hyp_53284 : IsMvpolyPolyTotDegExistsPred6) (p : Ideal (MvPolynomial (Fin n) K)) (hp : p.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1) (T : Finset (Fin n))
    (h_le_hyp_12420 : IsMvpolyPolyPropPred132 T p) (C : CoreArithmeticNs2430 n) (h_step_hyp_40454 : C.V = mvpolyPolyDef_1024 p) (P : ArtinGaloisNs1844 n) (hP : Over P C) :
    Indep P (C.S ∩ T) := by
  classical
  rcases (C.S ∩ T).eq_empty_or_nonempty with h0 | coeff_ne_zero_of_val_lem
  · rw [h0]
    exact complex_analytic_eq_lem_672 P
  rcases h_step_hyp_146 n C P (C.S ∩ T) hP coeff_ne_zero_of_val_lem Finset.inter_subset_left with h | ⟨i, hi, k, hk, hik, g, hg⟩
  · exact h
  exfalso
  have h_mem_hyp_4128 : i ∈ T := (Finset.mem_inter.1 hi).2
  have h_mem_hyp_2636 : k ∈ T := (Finset.mem_inter.1 hk).2
  have h_step_hyp_19120 : k ∈ C.S := (Finset.mem_inter.1 hk).1
  obtain ⟨N, hrel⟩ : ∃ N : ℕ, ∀ u ∈ MatrixLinearNs4, IsPolynomialRingsExistsPred266 N (artinGaloisDef_834 (P.β u k)) (artinGaloisDef_834 (P.β u i)) :=
    ⟨_, fun u hu => h_step_hyp_60476 g _ _ (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu k) (hg u hu)⟩
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h0 =>
    polynomial_rings_eq_lem_5200 _ _ (h0 ▸ hrel Complex.I complex_analytic_lt_lem_46))
  obtain ⟨Φ, -, hΦ⟩ := h_step_hyp_39536 N hN
  obtain ⟨y, hy, hny⟩ := h_le_hyp_12420.2 k h_mem_hyp_2636 i h_mem_hyp_4128 N (Ne.symm hik)
  have hc0 : Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ ≠ 0 :=
    fun h => hny ((hΦ _ _).1 h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K ℂ,
      ℓ (Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ) ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hc0 ((Module.forall_dual_apply_eq_zero_iff K _).1 hc)
  have h_step_hyp_10432 : ∀ z : Fin n → K, MvPolynomial.eval z (matrix_linear_prop_of_mvpoly_poly_lem_16 ℓ (IsSuppAbsLePred Φ k i)) =
      ℓ (Polynomial.evalEval (algebraMap K ℂ (z k)) (algebraMap K ℂ (z i)) Φ) := by
    intro z
    rw [artin_galois_eq_lem_6328, mvpoly_poly_eq_lem_1690]
    rfl
  have h_step_hyp_38824 : matrix_linear_prop_of_mvpoly_poly_lem_16 ℓ (IsSuppAbsLePred Φ k i) ∉ p := fun h => hℓ (by rw [← h_step_hyp_10432]; exact hy _ h)
  have hfin := (h_step_hyp_53284 K n p hp hdim _ h_step_hyp_38824).1
  obtain ⟨h_eq_hyp_8942, h_integrable_hyp_114⟩ := complex_analytic_eq_lem_786 hJ1 hJ2 C P hP k h_step_hyp_19120
  apply complex_analytic_prop_lem_124 h_eq_hyp_8942 h_integrable_hyp_114 (complex_analytic_prop_lem_88 K)
  apply (hfin.image (fun x => x k)).subset
  rintro a ⟨⟨u, hu, rfl⟩, a', ha'⟩
  have hxV : artinGaloisDef_534 (P.β u) ∈ mvpolyPolyDef_1024 p := h_step_hyp_40454 ▸ hP.1 u hu
  have hnp : MvPolynomial.X k - MvPolynomial.C a' ∉ p := by
    intro hmem
    apply h_integrable_hyp_114
    apply (Set.finite_singleton (algebraMap K ℂ a')).subset
    rintro b ⟨u', hu', rfl⟩
    have h3 := (h_step_hyp_40454 ▸ hP.1 u' hu' : artinGaloisDef_534 (P.β u') ∈ mvpolyPolyDef_1024 p) _ hmem
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h3
    exact h3
  have hx0 : artinGaloisDef_534 (P.β u) ∈ mvpolyPolyDef_906 p (MvPolynomial.X k - MvPolynomial.C a') := by
    refine ⟨hxV, ?_⟩
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero]
    exact ha'.symm
  obtain ⟨y', -, hxy⟩ := (h_step_hyp_53284 K n p hp hdim _ hnp).2 _ hx0
  refine ⟨artinGaloisDef_534 (P.β u), ⟨hxV, ?_⟩, rfl⟩
  have h1 : algebraMap K ℂ (y' k) = artinGaloisDef_834 (P.β u k) := (congrFun hxy k).symm
  have h2 : algebraMap K ℂ (y' i) = artinGaloisDef_834 (P.β u i) := (congrFun hxy i).symm
  rw [hxy, mvpoly_poly_eq_lem_44, h_step_hyp_10432, h1, h2, (hΦ _ _).2 (hrel u hu), map_zero, map_zero]

end

end PolynomialRingsNs360.E.PolynomialRingsDerivNs

namespace PolynomialRingsNs360.E

theorem complex_analytic_eq_lem_148 : IsPolynomialRingsEqPred634 := by
  intro h_step_hyp_146 h_step_hyp_39536 h_step_hyp_49998 _ hJ1 hJ2 h_step_hyp_53284 K _ _ _ n p hp hdim T h_le_hyp_12420 C h_step_hyp_40454 P hP
  exact PolynomialRingsDerivNs.matrix_linear_prop_of_matrix_lem h_step_hyp_146 h_step_hyp_39536 h_step_hyp_49998.1 hJ1 hJ2 h_step_hyp_53284 p hp hdim T h_le_hyp_12420 C h_step_hyp_40454 P hP

theorem complex_analytic_eq_lem_350 (h_step_hyp_146 : PolynomialRingsNs360.I.MatrixLinearNs1428) (h_step_hyp_53284 : IsMvpolyPolyTotDegExistsPred6) : EuclideanPlaneR2 :=
  complex_analytic_eq_lem_148 h_step_hyp_146 PolynomialRingsNs360.J.matrix_linear_eq_lem_9994 PolynomialRingsNs360.J.matrix_linear_eq_lem_8214 PolynomialRingsNs360.J.matrix_linear_eq_lem_4758 PolynomialRingsNs360.J.matrix_linear_eq_lem_2860
    PolynomialRingsNs360.J.matrix_linear_mem_lem_374 h_step_hyp_53284

end PolynomialRingsNs360.E
