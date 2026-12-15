import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

private lemma complex_analytic_eq_of_mvpoly_poly_lem_48 {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) :
    Continuous fun p : (d → ℂ) × ℂ => zmodDef_250 P p.1 p.2 := by
  have h : (fun p : (d → ℂ) × ℂ => zmodDef_250 P p.1 p.2) = fun p =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval p.1 (P.coeff i) * p.2 ^ i := by
    funext p
    unfold zmodDef_250
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp [Polynomial.coeff_map]
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma cont_eq_lem_158 {g : CoreArithmeticNs1034} {m e : Type} [Fintype m] [Fintype e] (U : MatrixLinearNs1134 g m)
    {q : TensorLiouvilleUltraNs g e} (hq : q.1 ∈ U.Ω) (j : m ⊕ e) :
    ContinuousAt (fun q' : TensorLiouvilleUltraNs g e => Sum.elim (U.x q'.1) q'.2 j) q := by
  cases j with
  | inl i => exact (continuous_apply i).continuousAt.comp ((U.matrix_linear_eq_lem_6810 _ hq).continuousAt.comp continuousAt_fst)
  | inr k => exact (continuous_apply k).continuousAt.comp continuousAt_snd

private lemma analytic_mem_of_mvpoly_poly_lem {g : CoreArithmeticNs1034} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
    (hA : IsInjExistsPred34) (U : MatrixLinearNs1134 g m) (Q : ComplexAnalyticNs60 d (m ⊕ e)) (polynomial_rings_lt_lem_158 : d → ℂ)
    (hw0 : MvPolynomial.eval polynomial_rings_lt_lem_158 Q.h ≠ 0) (q : TensorLiouvilleUltraNs g e) (hq : q.1 ∈ U.Ω) :
    ∃ N ∈ 𝓝 polynomial_rings_lt_lem_158, ∃ O : Set (TensorLiouvilleUltraNs g e), IsOpen O ∧ q ∈ O ∧ ∃ σ : (d → ℂ) → TensorLiouvilleUltraNs g e,
      AnalyticOnNhd ℂ σ N ∧ ∀ w ∈ N, (σ w).1 ∈ U.Ω ∧ ∀ q' ∈ O, CoreArithmeticOneNs U Q w q' → q' = σ w := by
  by_cases hs : CoreArithmeticOneNs U Q polynomial_rings_lt_lem_158 q
  · obtain ⟨σ, hσ, h_le_hyp_11494, hloc⟩ := hA g m d e U Q polynomial_rings_lt_lem_158 q hs
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hloc
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := hloc
    obtain ⟨O, hO, hOo, h_poly_hyp_98⟩ := _root_.eventually_nhds_iff.1 hpb
    have h_step_hyp_61992 : ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (σ w).1 ∈ U.Ω := by
      have hc : ContinuousAt (fun w => (σ w).1) polynomial_rings_lt_lem_158 := continuousAt_fst.comp hσ.continuousAt
      exact hc.preimage_mem_nhds (by rw [h_le_hyp_11494]; exact U.isOpen.mem_nhds hq)
    exact ⟨{w | pa w ∧ AnalyticAt ℂ σ w ∧ (σ w).1 ∈ U.Ω}, hpa.and (hσ.eventually_analyticAt.and h_step_hyp_61992),
      O, hOo, h_poly_hyp_98, σ, fun w hw => hw.2.1,
      fun w hw => ⟨hw.2.2, fun q' hq' h_exists_hyp_20 => hp hw.1 (hO q' hq') h_exists_hyp_20⟩⟩
  · obtain ⟨j, hj⟩ : ∃ j, zmodDef_250 (Q.P j) polynomial_rings_lt_lem_158 (Sum.elim (U.x q.1) q.2 j) ≠ 0 := by
      by_contra h
      push Not at h
      exact hs ⟨hw0, hq, h⟩
    have matrix_linear_eq_lem_10524 : ContinuousAt (fun p : (d → ℂ) × TensorLiouvilleUltraNs g e => Sum.elim (U.x p.2.1) p.2.2 j) (polynomial_rings_lt_lem_158, q) :=
      ContinuousAt.comp (g := fun q' : TensorLiouvilleUltraNs g e => Sum.elim (U.x q'.1) q'.2 j) (f := Prod.snd)
        (cont_eq_lem_158 U hq j) continuousAt_snd
    have hc : ContinuousAt
        (fun p : (d → ℂ) × TensorLiouvilleUltraNs g e => zmodDef_250 (Q.P j) p.1 (Sum.elim (U.x p.2.1) p.2.2 j)) (polynomial_rings_lt_lem_158, q) :=
      (complex_analytic_eq_of_mvpoly_poly_lem_48 (Q.P j)).continuousAt.comp (f := fun p : (d → ℂ) × TensorLiouvilleUltraNs g e =>
        (p.1, Sum.elim (U.x p.2.1) p.2.2 j))
        (continuousAt_fst.prodMk matrix_linear_eq_lem_10524)
    have coeff_ne_zero_of_val_lem := hc.eventually_ne hj
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at coeff_ne_zero_of_val_lem
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨O, hO, hOo, h_poly_hyp_98⟩ := _root_.eventually_nhds_iff.1 hpb
    exact ⟨{w | pa w}, hpa, O, hOo, h_poly_hyp_98, fun _ => q, fun _ _ => analyticAt_const,
      fun w hw => ⟨hq, fun q' hq' h_exists_hyp_20 => (hp hw (hO q' hq') (h_exists_hyp_20.2.2 j)).elim⟩⟩

theorem complex_analytic_eq_lem_688 : IsComplexAnalyticEqPred8 := by
  intro hA hB g m d e _ _ _ U Q polynomial_rings_lt_lem_158 hw0
  obtain ⟨K, hK, h_subset_hyp_24, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hB g m d e U Q polynomial_rings_lt_lem_158 hw0
  choose N hN O hO h_poly_hyp_98 σ hσ h_mem_hyp_1556 using
    fun q : K => analytic_mem_of_mvpoly_poly_lem hA U Q polynomial_rings_lt_lem_158 hw0 q.1 (h_subset_hyp_24 q.1 q.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : K => O i) (fun i => hO i)
    (fun q hq => Set.mem_iUnion.2 ⟨⟨q, hq⟩, h_poly_hyp_98 ⟨q, hq⟩⟩)
  have core_arithmetic_eq_lem_7230 : ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, MvPolynomial.eval w Q.h ≠ 0 ∧
      (∀ q, CoreArithmeticOneNs U Q w q → ∃ γ ∈ U.Γ, IsAbsEqPred26 γ q ∈ K) ∧ ∀ i ∈ t, w ∈ N i :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hw0).and
      (matrix_linear_eq_of_mvpoly_poly_lem_12.and ((Filter.eventually_all_finset t).2 fun i _ => hN i))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 core_arithmetic_eq_lem_7230
  refine ⟨r, hr, (fun i : K => (σ i, O i)) '' (t : Set K), t.finite_toSet.image _,
    fun w hw => (hball w hw).1, ?_, ?_⟩
  · rintro b ⟨i, hi, rfl⟩
    have hsub : ball polynomial_rings_lt_lem_158 r ⊆ N i := fun w hw => (hball w hw).2.2 i hi
    exact ⟨(hσ i).mono hsub, hO i, fun w hw => h_mem_hyp_1556 i w (hsub hw)⟩
  · intro w hw q hq
    obtain ⟨γ, hγ, h_mem_hyp_154⟩ := (hball w hw).2.1 q hq
    obtain ⟨i, hi, h_step_hyp_10958⟩ := Set.mem_iUnion₂.1 (ht h_mem_hyp_154)
    exact ⟨γ, hγ, (σ i, O i), ⟨i, hi, rfl⟩, h_step_hyp_10958⟩

end PureShimura.ComplexAnalyticNs6
