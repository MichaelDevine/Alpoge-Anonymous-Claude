import Mathlib
import Proofs.MvPolynomial.MvpolyIdealAlgHom4
import Proofs.MvPolynomial.MvpolyComplexAnalyticLe
import Proofs.Matrix.MatrixComplexAnalytic5
import Proofs.Polynomial.PolyPowerSeriesMatrixEq3
import Proofs.Matrix.MatrixDetSubmodule5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.E.AuxNs939

open Metric

noncomputable section

theorem aux_sym_1414 : IsOpen AuxNs14 := isOpen_lt continuous_const Complex.continuous_im

theorem aux_sym_3350 : IsPreconnected AuxNs14 := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem complex_mem_lem_78 : Complex.I ∈ AuxNs14 := by
  show (0 : ℝ) < Complex.I.im
  simp

theorem aux_lem_21819 {n : ℕ} (P : AuxStruct203 n) : Indep P ∅ := by
  intro Q hQ
  have : IsEmpty (↥(∅ : Finset (Fin n))) := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  have h0 := hQ Complex.I complex_mem_lem_78
  rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
  rw [MvPolynomial.eval_C] at h0
  rw [h0, map_zero]

def aux_sym_18 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) : MvPolynomial (Fin n) ℂ :=
  Φ.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k)) (MvPolynomial.X i)

theorem mvpoly_poly_eq_of_complex_lem_4 {n : ℕ} (a : Polynomial ℂ) (k : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X k) a) = a.eval (x k) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m c => simp [Polynomial.eval₂_monomial]

theorem mvpoly_poly_eq_of_complex_lem_9 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (aux_sym_18 Φ k i) = Polynomial.evalEval (x k) (x i) Φ := by
  unfold aux_sym_18
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m a =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, mvpoly_poly_eq_of_complex_lem_4]

def aux_sym_378 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) K :=
  ∑ m ∈ Ψ.support, MvPolynomial.monomial m (ℓ (Ψ.coeff m))

theorem aux_sym_6780 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) (z : Fin n → K) :
    MvPolynomial.eval z (aux_sym_378 ℓ Ψ) = ℓ (MvPolynomial.eval (toC z) Ψ) := by
  rw [MvPolynomial.eval_eq' (toC z) Ψ]
  unfold aux_sym_378
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have h : (∏ j, toC z j ^ m j) = algebraMap K ℂ (∏ j, z j ^ m j) := by
    simp [toC, map_prod, map_pow]
  have h2 : Ψ.coeff m * algebraMap K ℂ (∏ j, z j ^ m j) = (∏ j, z j ^ m j) • Ψ.coeff m := by
    rw [Algebra.smul_def, mul_comm]
  rw [h, h2, map_smul, smul_eq_mul, mul_comm]

theorem mvpoly_alg_hom_eq_lem_2 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K)
    (F : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (toC y) F = algebraMap K ℂ (MvPolynomial.eval y F) := by
  unfold toC
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

theorem alg_hom_complex_mem_lem_2 (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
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

theorem alg_hom_complex_lem_19 (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Dense (Set.range (algebraMap K ℂ)) := by
  obtain ⟨ι, hι⟩ := alg_hom_complex_mem_lem_2 K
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

theorem of_complex_lem_910 {W D : Set ℂ} (hW : IsOpen W) (hinf : W.Infinite) (hD : Dense D) :
    (W ∩ D).Infinite := by
  intro hfin
  rcases (W \ (W ∩ D)).eq_empty_or_nonempty with h | h
  · exact hinf (hfin.subset (Set.sdiff_eq_empty.1 h))
  · obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _ (hW.sdiff hfin.isClosed) h
    exact hx.2 ⟨hx.1, hxD⟩

theorem aux_subset_lem_147 (hJ1 : aux_sym_1422.P.aux_sym_6704) (hJ2 : aux_sym_1422.P.aux_sym_2033) : ∀ s ⊆ AuxNs14, IsOpen s → IsOpen (aux_sym_5590 '' s) := by
  have han : AnalyticOnNhd ℂ aux_sym_5590 AuxNs14 := hJ1.1.1.analyticOnNhd aux_sym_1414
  rcases han.is_constant_or_isOpen aux_sym_3350 with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := hJ2 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [complex_eq_lem_22, hτ] at this
    simp at this
  · exact h

theorem complex_deriv_lem_135 : Differentiable ℂ aux_sym_2758 := fun _ =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I)).cexp)

theorem aux_lem_25458 {n : ℕ} (hJ1 : aux_sym_1422.P.aux_sym_6704) (hJ2 : aux_sym_1422.P.aux_sym_2033) (C : AuxStruct209 n) (P : AuxStruct203 n)
    (hP : Over P C) (k : Fin n) (hk : k ∈ C.S) :
    IsOpen ((fun u => aux_sym_5590 (P.β u k)) '' AuxNs14) ∧ ((fun u => aux_sym_5590 (P.β u k)) '' AuxNs14).Infinite := by
  have h1 : DifferentiableOn ℂ (fun u : ℂ => (P.e k : ℂ) * u) AuxNs14 :=
    (differentiable_id.const_mul _).differentiableOn
  have h2 : DifferentiableOn ℂ (fun u => P.φ k (aux_sym_2758 u)) AuxNs14 :=
    (P.diff k).comp complex_deriv_lem_135.differentiableOn
      (fun _ hu => aux_sym_1422.P.AuxNs1651.complex_dist_mem_lem_9 hu)
  have hd : DifferentiableOn ℂ (fun u => P.β u k) AuxNs14 := h1.add h2
  rcases (hd.analyticOnNhd aux_sym_1414).is_constant_or_isOpen aux_sym_3350 with
    ⟨w, hw⟩ | ho
  · exact absurd ⟨w, hw⟩ (hP.2.2 k hk)
  have hV : IsOpen ((fun u => P.β u k) '' AuxNs14) := ho AuxNs14 subset_rfl aux_sym_1414
  have hVs : (fun u => P.β u k) '' AuxNs14 ⊆ AuxNs14 := by
    rintro _ ⟨u, hu, rfl⟩
    exact aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu k
  have hVn : ((fun u => P.β u k) '' AuxNs14).Nonempty := ⟨_, Complex.I, complex_mem_lem_78, rfl⟩
  have heq : (fun u => aux_sym_5590 (P.β u k)) '' AuxNs14 = aux_sym_5590 '' ((fun u => P.β u k) '' AuxNs14) :=
    (Set.image_image aux_sym_5590 (fun u => P.β u k) AuxNs14).symm
  rw [heq]
  exact ⟨aux_subset_lem_147 hJ1 hJ2 _ hVs hV, aux_sym_1422.P.AuxNs1651.of_complex_lem_266 hJ1 hV hVs hVn⟩

theorem aux_sym_216 {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ] {n : ℕ}
    (h_step_109 : aux_sym_1422.I.aux_sym_5475) (h_step_34922 : aux_sym_1422.J.polyComplexDef_5) (h_step_53520 : aux_sym_1422.J.matrixDetComplexDef_52) (hJ1 : aux_sym_1422.P.aux_sym_6704) (hJ2 : aux_sym_1422.P.aux_sym_2033)
    (h_step_47182 : mvpolyDef_53) (p : Ideal (MvPolynomial (Fin n) K)) (hp : p.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1) (T : Finset (Fin n))
    (h_step_44574 : mvpolyIdealAlgHomDef_14 T p) (C : AuxStruct209 n) (h_step_35719 : C.V = mvpolyIdealComplexDef_50 p) (P : AuxStruct203 n) (hP : Over P C) :
    Indep P (C.S ∩ T) := by
  classical
  rcases (C.S ∩ T).eq_empty_or_nonempty with h0 | aux_sym_8036
  · rw [h0]
    exact aux_lem_21819 P
  rcases h_step_109 n C P (C.S ∩ T) hP aux_sym_8036 Finset.inter_subset_left with h | ⟨i, hi, k, hk, hik, g, hg⟩
  · exact h
  exfalso
  have h_step_53039 : i ∈ T := (Finset.mem_inter.1 hi).2
  have h_step_33949 : k ∈ T := (Finset.mem_inter.1 hk).2
  have h_step_16911 : k ∈ C.S := (Finset.mem_inter.1 hk).1
  obtain ⟨N, hrel⟩ : ∃ N : ℕ, ∀ u ∈ AuxNs14, complexDef_349 N (aux_sym_5590 (P.β u k)) (aux_sym_5590 (P.β u i)) :=
    ⟨_, fun u hu => h_step_53520 g _ _ (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu k) (hg u hu)⟩
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h0 =>
    of_complex_lem_649 _ _ (h0 ▸ hrel Complex.I complex_mem_lem_78))
  obtain ⟨Φ, -, hΦ⟩ := h_step_34922 N hN
  obtain ⟨y, hy, hny⟩ := h_step_44574.2 k h_step_33949 i h_step_53039 N (Ne.symm hik)
  have hc0 : Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ ≠ 0 :=
    fun h => hny ((hΦ _ _).1 h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K ℂ,
      ℓ (Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ) ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hc0 ((Module.forall_dual_apply_eq_zero_iff K _).1 hc)
  have h_step_9177 : ∀ z : Fin n → K, MvPolynomial.eval z (aux_sym_378 ℓ (aux_sym_18 Φ k i)) =
      ℓ (Polynomial.evalEval (algebraMap K ℂ (z k)) (algebraMap K ℂ (z i)) Φ) := by
    intro z
    rw [aux_sym_6780, mvpoly_poly_eq_of_complex_lem_9]
    rfl
  have h_step_34296 : aux_sym_378 ℓ (aux_sym_18 Φ k i) ∉ p := fun h => hℓ (by rw [← h_step_9177]; exact hy _ h)
  have hfin := (h_step_47182 K n p hp hdim _ h_step_34296).1
  obtain ⟨h_step_51250, h_step_34015⟩ := aux_lem_25458 hJ1 hJ2 C P hP k h_step_16911
  apply of_complex_lem_910 h_step_51250 h_step_34015 (alg_hom_complex_lem_19 K)
  apply (hfin.image (fun x => x k)).subset
  rintro a ⟨⟨u, hu, rfl⟩, a', ha'⟩
  have hxV : aux_sym_3524 (P.β u) ∈ mvpolyIdealComplexDef_50 p := h_step_35719 ▸ hP.1 u hu
  have hnp : MvPolynomial.X k - MvPolynomial.C a' ∉ p := by
    intro hmem
    apply h_step_34015
    apply (Set.finite_singleton (algebraMap K ℂ a')).subset
    rintro b ⟨u', hu', rfl⟩
    have h3 := (h_step_35719 ▸ hP.1 u' hu' : aux_sym_3524 (P.β u') ∈ mvpolyIdealComplexDef_50 p) _ hmem
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h3
    exact h3
  have hx0 : aux_sym_3524 (P.β u) ∈ mvpolyIdealComplexDef_44 p (MvPolynomial.X k - MvPolynomial.C a') := by
    refine ⟨hxV, ?_⟩
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero]
    exact ha'.symm
  obtain ⟨y', -, hxy⟩ := (h_step_47182 K n p hp hdim _ hnp).2 _ hx0
  refine ⟨aux_sym_3524 (P.β u), ⟨hxV, ?_⟩, rfl⟩
  have h1 : algebraMap K ℂ (y' k) = aux_sym_5590 (P.β u k) := (congrFun hxy k).symm
  have h2 : algebraMap K ℂ (y' i) = aux_sym_5590 (P.β u i) := (congrFun hxy i).symm
  rw [hxy, mvpoly_alg_hom_eq_lem_2, h_step_9177, h1, h2, (hΦ _ _).2 (hrel u hu), map_zero, map_zero]

end

end aux_sym_1422.E.AuxNs939

namespace aux_sym_1422.E

theorem aux_lem_5216 : auxDef_5649 := by
  intro h_step_109 h_step_34922 h_step_44233 _ hJ1 hJ2 h_step_47182 K _ _ _ n p hp hdim T h_step_44574 C h_step_35719 P hP
  exact AuxNs939.aux_sym_216 h_step_109 h_step_34922 h_step_44233.1 hJ1 hJ2 h_step_47182 p hp hdim T h_step_44574 C h_step_35719 P hP

theorem aux_lem_11159 (h_step_109 : aux_sym_1422.I.aux_sym_5475) (h_step_47182 : mvpolyDef_53) : AuxNs119 :=
  aux_lem_5216 h_step_109 aux_sym_1422.J.aux_lem_23684 aux_sym_1422.J.aux_lem_19443 aux_sym_1422.J.aux_lem_11355 aux_sym_1422.J.aux_lem_6848
    aux_sym_1422.J.aux_lem_4689 h_step_47182

end aux_sym_1422.E
