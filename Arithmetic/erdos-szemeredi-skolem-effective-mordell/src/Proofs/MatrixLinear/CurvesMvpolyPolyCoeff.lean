module

public import Proofs.ArtinGalois.CurvesCardStruct24

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open MvPolynomial
open scoped Polynomial

private lemma mvpoly_poly_coeff_eq_lem_32 {R J : Type} [CommRing R] [DecidableEq J] (i : J) (n : ℕ)
    (p : MvPolynomial J R) :
    (aeval (fun m => if m = i then (X i : MvPolynomial J R) else 0) p).coeff
        (Finsupp.single i n) = p.coeff (Finsupp.single i n) := by
  induction p using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [aeval_monomial, coeff_monomial]
    by_cases h : ∃ m, m ≠ i ∧ β m ≠ 0
    · obtain ⟨m, hm, hβ⟩ := h
      have hz : β.prod (fun a k => (if a = i then (X i : MvPolynomial J R) else 0) ^ k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hβ) (by simp [hm, zero_pow hβ])
      have coeff_ne_zero_of_val_lem : β ≠ Finsupp.single i n := by
        intro heq
        apply hβ
        rw [heq, Finsupp.single_apply]
        simp [Ne.symm hm]
      rw [hz, mul_zero]
      simp [coeff_ne_zero_of_val_lem]
    · push Not at h
      have hβ : β = Finsupp.single i (β i) := by
        ext m
        by_cases hm : m = i
        · subst hm; simp
        · simp [Ne.symm hm, h m hm]
      rw [hβ, Finsupp.prod_single_index (by simp), ite_eq_left (rfl : i = i), algebraMap_eq,
        coeff_C_mul, coeff_X_pow]
      by_cases hk : Finsupp.single i (β i) = Finsupp.single i n
      · simp [hk]
      · simp [hk]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    exact congrArg₂ (· + ·) hp hq

private lemma coeff_sum_eq_lem_48 {R A J : Type} [CommRing R] [Fintype J]
    (u : J → A → R) (i : J) (β : A →₀ ℕ) (r : R) :
    (aeval (fun a => ∑ j, C (u j a) * X j) (monomial β r)).coeff
        (Finsupp.single i (β.sum fun _ k => k)) = aeval (u i) (monomial β r) := by
  classical
  rw [← mvpoly_poly_coeff_eq_lem_32 i, ← AlgHom.comp_apply, comp_aeval]
  have hL : ∀ a, aeval (fun m => if m = i then (X i : MvPolynomial J R) else 0)
      (∑ j, C (u j a) * X j) = C (u i a) * X i := by
    intro a
    simp [map_sum, mul_ite, mul_zero, Finset.sum_ite_eq']
  simp only [hL, aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hc : (C r * ∏ a ∈ β.support, C (u i a) ^ β a : MvPolynomial J R) =
      C (r * ∏ a ∈ β.support, u i a ^ β a) := by
    simp [map_prod, map_pow, C_mul]
  rw [← mul_assoc, algebraMap_eq, hc, coeff_C_mul, coeff_X_pow]
  simp [Finsupp.sum]

private lemma coeff_eq_of_mvpoly_poly_lem_356 {R A J : Type} [CommRing R] [Fintype J] (u : J → A → R) (i : J)
    {H : MvPolynomial A R} {n : ℕ} (hH : H.IsHomogeneous n) :
    (mvpolyPolyDerivDef_50 u H).coeff (Finsupp.single i n) = aeval (u i) H := by
  unfold mvpolyPolyDerivDef_50
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hd := hH (mem_support_iff.1 hβ)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hd
  rw [← hd]
  exact coeff_sum_eq_lem_48 u i β _

private lemma matrix_linear_prop_of_mvpoly_poly_lem_514 {F L A : Type} [Field F] [Field L] (z : Arithmetic2.V.CoreArithmeticNs62 L F)
    {H : MvPolynomial A L} {n : ℕ} (hH : H.IsHomogeneous n) : (absZmodDef_42 z H).IsHomogeneous n := by
  unfold absZmodDef_42
  refine IsHomogeneous.sum _ _ _ fun β hβ => isHomogeneous_monomial _ ?_
  have hd := hH (mem_support_iff.1 hβ)
  rw [Finsupp.degree_apply]
  simpa [Finsupp.weight_apply, Finsupp.sum] using hd

private lemma witt_subspace_eq_zero_lem_200 {F L : Type} [Field F] [Field L] (z : Arithmetic2.V.CoreArithmeticNs62 L F) :
    z.val 0 = 0 := by
  unfold Arithmetic2.V.CoreArithmeticNs62.val
  split_ifs with h
  · exact map_zero z.φ
  · rfl

private lemma matrix_linear_mem_lem_2630 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : CombinatoricsGraphNs10 F K} {y : K} {H : ℝ} {O : points_2 F K} (hO : WittSubspaceSystemNs 𝓑 y H O) (b : 𝓑.WittSubspaceNs16) :
    𝓑.s b ∈ O.1 := by
  unfold CombinatoricsGraphNs10.s
  exact mul_mem (pow_mem (hO.2.2 _ (Or.inl rfl)).1 _)
    (hO.2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1

theorem matrix_linear_eq_lem_7720 : IsArtinGaloisEqPred1370 := by
  intro _ h_mem_hyp_3310 h_step_hyp_336 h_ne_zero_hyp_1314 h_step_hyp_32780 h_step_hyp_55246 G hNF F K _ _ _ _ 𝓑 P₀ y g D₀ H q M _ _ P i hS hq hN hI _
  by_contra hcon
  push Not at hcon
  obtain ⟨P'⟩ := h_ne_zero_hyp_1314 F K hS.polynomial_rings_mem_of_has_deriv_deriv_lem 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)
  have hstab : ∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1 := fun j => (hq j).1
  obtain ⟨z₀, hz₀⟩ := h_step_hyp_336 F K 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty) P' (Sum.elim q Empty.elim)
    (by rintro (j | e); exacts [hstab j, e.elim])
  obtain ⟨j₀⟩ := hI
  obtain ⟨z', hz'⟩ := h_step_hyp_336 F K 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M) P (Sum.elim q fun _ => q j₀)
    (by rintro (j | m); exacts [hstab j, hstab j₀])
  have hsq : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => matrix_linear_mem_lem_2630 (hq j) b
  have witt_subspace_eq_zero_lem_174 : ∀ e ≤ Fintype.card 𝓑.WittSubspaceNs16, ∀ D, D₀ ≤ D → D ≤ G (g + D₀) →
      aeval (fun a => value_2 (q j₀) (𝓑.s a)) (absZmodDef_42 z₀ (mvpolyPolyDef_744 P' e D)) = 0 := by
    intro e he D hD hD'
    have zmodDef_48 := (h_step_hyp_55246 F K 𝓑 q M (fun _ => q j₀) P' z₀ P z' h_step_hyp_32780 hstab hN hsq
      (fun _ => hsq j₀) hz₀ hz' e D (Finsupp.single i (D ^ 2))).2
    rw [coeff_eq_of_mvpoly_poly_lem_356 _ i ((h_mem_hyp_3310 F K 𝓑 M P).2 e D).1, hcon e he D hD hD', witt_subspace_eq_zero_lem_200,
      coeff_eq_of_mvpoly_poly_lem_356 _ i (matrix_linear_prop_of_mvpoly_poly_lem_514 z₀ ((h_mem_hyp_3310 F K 𝓑 Empty P').2 e D).1)] at zmodDef_48
    exact zmodDef_48.symm
  have core_arithmetic_eq_lem_15176 := hNF F K 𝓑 P₀ y g D₀ H q P' z₀ hS hq hN hz₀
    (algebraMap F (AlgebraicClosure F) ∘ fun a => value_2 (q j₀) (𝓑.s a)) (by
      intro e he D hD hD'
      rw [MvPolynomial.aeval_algebraMap_apply, witt_subspace_eq_zero_lem_174 e he D hD hD', map_zero])
  apply hN.2.2
  refine Matrix.det_eq_zero_of_row_eq_zero j₀ fun b => ?_
  have := congrFun core_arithmetic_eq_lem_15176 b
  simpa using this

end Corollaries.Curves
