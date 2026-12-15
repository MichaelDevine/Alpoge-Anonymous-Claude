import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart4
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_eq_lem_4032 : IsPolynomialRingsEqPred938 := by
  intro val_fld_4862 val_fld_6506 c1 val_fld_4870 val_fld_3594 f1 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 g m _ U P hP IsConvexMeasureExistsPred82
  set Z := MvPolynomial.zeroLocus ℂ P with h_step_hyp_32496
  have h_mem_hyp_1406 : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have coeff_ne_zero_of_val_lem : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at h_mem_hyp_1406
    exact hP.ne_top h_mem_hyp_1406.symm
  obtain ⟨s, hind, halg⟩ := (val_fld_4862 _ m Z id).1 coeff_ne_zero_of_val_lem
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have h_inj_hyp_40 : ComplexAnalyticNs160 Z fun z => z ∘ i := hind.complex_analytic_eq_of_inj_lem e.injective
  have h_step_hyp_4280 : ∀ j, ComplexAnalyticNs22 Z (fun z => z ∘ i) fun z => z j := fun j =>
    ComplexAnalyticNs22.complex_analytic_prop_of_inj_lem e.symm.injective (by simpa [i] using halg j)
  choose R hR h_step_hyp_14068 using h_step_hyp_4280
  obtain ⟨Q, hQ⟩ := val_fld_6506 (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, zmodDef_250 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => zmodDef_250 A (z ∘ i) (z j)) hc
    have h2 := h_step_hyp_14068 j z hz
    simp only [zmodDef_250, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ h_inj_hyp_40 heq
  rw [h_mem_hyp_1406] at hdom
  have polynomial_rings_eq_lem_148 : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [h_step_hyp_32496, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨polynomial_rings_lt_lem_158, σ, hσ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := linear_recurrence_eq_lem_228 g m _ U Q Z i polynomial_rings_eq_lem_148 IsConvexMeasureExistsPred82 heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and matrix_linear_eq_of_mvpoly_poly_lem_12.eventually_nhds)
  have h_coeff_eq_hyp_48 : ∀ w ∈ ball polynomial_rings_lt_lem_158 r, (w, σ w) ∈ IsMvpolyPolyAbsEventuallyPred U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := polynomial_rings_lt_lem_158) hr
  obtain ⟨Γ, hΓ, hcov⟩ := val_fld_4870 g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158) (h_coeff_eq_hyp_48 _ h0)
  have hgr : ∀ᶠ w in 𝓝 polynomial_rings_lt_lem_158, (w, σ w) ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U Q) (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball polynomial_rings_lt_lem_158 r) := (convex_ball polynomial_rings_lt_lem_158 r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_coeff_eq_hyp_48 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have h_step_hyp_61992 : ∀ p ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U Q) (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_coeff_eq_hyp_48 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U Q) (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158), ∀ j,
      AnalyticAt ℂ (fun q : WittSubspaceNs134 g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : WittSubspaceNs134 g (Fin s.card) Empty => q.2.1) (U.matrix_linear_eq_lem_6810 _ (h_step_hyp_61992 p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U Q) (polynomial_rings_lt_lem_158, σ polynomial_rings_lt_lem_158),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨h_step_hyp_61992 p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact val_fld_3594 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨polynomial_rings_lt_lem_158, σ, hσ.continuousAt, (hgr.and matrix_linear_eq_of_mvpoly_poly_lem_12).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact val_fld_3594 g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨polynomial_rings_lt_lem_158, σ, hσ.continuousAt, (hgr.and matrix_linear_eq_of_mvpoly_poly_lem_12).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q.h, _, Γ, hΓ, hcov, hconn, hS,
    linear_recurrence_eq_lem_836 g m U _ P i Q.h _ Γ hP h_inj_hyp_40 (fun j => ⟨R j, hR j, h_step_hyp_14068 j⟩) hΓ hcov hconn.nonempty hS⟩

theorem matrix_linear_eq_lem_4786 : IsMatrixLinearEqPred1120 := by
  intro polynomial_rings_prop_lem_952 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 val_fld_3542 log_sum_prod_exists_lem linear_recurrence_eq_lem_360 linear_recurrence_iff_lem_14 h_step_hyp_60644 val_fld_1970 mon matrix_linear_eq_zero_lem_1696 g
  obtain ⟨M₀, prop_fld_1538, h_step_hyp_24042⟩ := polynomial_rings_prop_lem_952 g
  refine ⟨M₀, prop_fld_1538, fun M hM hd W hW => ?_⟩
  obtain ⟨𝒯, hL⟩ := h_step_hyp_24042 M hM hd
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
  have hWs : ∀ τ ∈ W, τ ∈ absDef_314 g := fun τ h => by
    obtain ⟨T, -, rfl⟩ := hW.1
    exact h.1
  have h_mem_hyp_3800 : ∀ τ ∈ W, sym (mvpolyPolySuppDef_10 τ) = τ ∧ mvpolyPolySuppDef_10 τ ∈ ArtinGaloisNs2080 g := fun τ h => by
    have := (core_arithmetic_eq_lem_9840 g).1 τ (hWs τ h)
    exact ⟨this, by show sym _ ∈ absDef_314 g; rw [this]; exact hWs τ h⟩
  obtain ⟨h_le_hyp_8912, hτ1⟩ := hW.2.1
  obtain ⟨T, hT, hχ⟩ := hB.polynomial_rings_prop_of_mvpoly_poly_lem_412 h_le_hyp_8912 (hWs _ hτ1)
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
  obtain ⟨U, hΓ, h_step_hyp_61992, hx⟩ := log_sum_prod_exists_lem g M 𝒯 hL c₀ T hT
  obtain ⟨P, hP, IsConvexMeasureExistsPred82, hiff⟩ := linear_recurrence_iff_lem_14 g M 𝒯 hL c₀ T hT W hW ⟨mvpolyPolySuppDef_10 h_le_hyp_8912, ⟨(h_mem_hyp_3800 _ hτ1).2, by
    rw [(h_mem_hyp_3800 _ hτ1).1]
    exact ⟨Finset.prod_ne_zero_iff.1 hχ c₀ hc₀, hχ⟩⟩, by rw [(h_mem_hyp_3800 _ hτ1).1]; exact hτ1⟩
  obtain ⟨n, i, h, S, Γ, hle, hcov, hconn, hS, h_step_hyp_22042⟩ := h_step_hyp_60644 g _ U P hP (by rw [h_step_hyp_61992, hx]; exact IsConvexMeasureExistsPred82)
  rw [h_step_hyp_61992, hx] at hS
  rw [hx] at h_step_hyp_22042
  rw [hΓ] at hle
  have hH : ∀ p ∈ S, p.2.1 ∈ ArtinGaloisNs2080 g := fun p hp => (hS p hp).1.1
  obtain ⟨𝔫, hn⟩ := mon g _ _ h S Γ hcov hconn g (ConvexMeasureNs2114.matrixLinearDef_480 S Γ hH)
  obtain ⟨F, hF, hF0⟩ := (linear_recurrence_eq_lem_360 g M c₀ T (hB.card T hT)).1 (MvPolynomial.rename i h)
  simp only [MvPolynomial.eval_rename] at hF0
  have h_mem_hyp_3230 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hS p hp).1).1 (hS p hp).2.1
  refine ⟨(fun p => sym p.2.1) '' S, F, 𝔫, ?_, hF, ?_, fun τ hτ h0 => ?_, ?_, ?_, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_mem_hyp_3230 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_mem_hyp_3230 p hp, (hF0 _ (hH p hp)).2 ⟨(hS p hp).1, by rw [(hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h1, h2⟩ := h_mem_hyp_3800 τ hτ
    obtain ⟨h3, h4⟩ := (hF0 _ h2).1 (by rwa [h1])
    obtain ⟨p, hp, hpx⟩ := h_step_hyp_22042 _ ((hiff _ h3).2 (by rwa [h1])) h4
    have h5 := (hS p hp).1.2.1
    have core_arithmetic_eq_lem_23628 := h3.2.1
    rw [h1] at core_arithmetic_eq_lem_23628
    obtain ⟨γ, hγ, hh⟩ := hB.sep _ (hH p hp) τ (hWs τ hτ)
      ⟨matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym p.2.1) c₀, div_ne_zero core_arithmetic_eq_lem_23628 h5, funext fun k => by
        have := congrFun hpx (some k)
        simp only [complexAnalyticDef_102, Option.elim, artin_galois_eq_lem_56, h1] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ core_arithmetic_eq_lem_23628]⟩
    exact ⟨γ, hγ, _, ⟨p, hp, rfl⟩, hh⟩
  · rintro M' _ ⟨k, R, -, -, rfl⟩ _ ⟨k', R', -, -, rfl⟩ h0
    have han : ∀ R : MvPolynomial (MatrixLinearNs1568 g M') ℂ, ∀ p ∈ S,
        AnalyticAt ℂ (fun q : WittSubspaceNs134 g (Fin n) Empty => MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M' (sym q.2.1)) R) p := fun R p hp =>
      AnalyticAt.aeval_mvPolynomial (fun c => AnalyticAt.comp (f := fun q : WittSubspaceNs134 g (Fin n) Empty => q.2.1)
        ((val_fld_3542 g _).1.1 _ (hH p hp)) (analyticAt_fst.comp analyticAt_snd)) R
    refine (val_fld_1970 g _ _ h S Γ hcov hconn.isPreconnected _ _
      fun p hp => ⟨han R p hp, han R' p hp, h0 _ ⟨p, hp, rfl⟩⟩).imp ?_ ?_ <;>
    · rintro hh _ ⟨p, hp, rfl⟩
      exact hh p hp
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨⟨hH p hp, hn.sp, fun A hA => hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩,
      fun 𝔪 hm => matrix_linear_eq_zero_lem_1696 g _ _ h S Γ hcov hconn g _ 𝔫 hn p hp 𝔪 (by rw [sum_eq_lem_2214] at hm; exact hm)⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hH q hq, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  · obtain ⟨s, k, hs, hk⟩ := hn.span A hA
    refine ⟨s.card, fun j => k (s.equivFin.symm j), fun j => s.equivFin.symm j, fun j => ?_, fun Y _ => ?_⟩
    · obtain ⟨δ, hδ⟩ := hs _ (s.equivFin.symm j).2
      have hγ : (s.equivFin.symm j).1 ∈ Γ := hδ ▸ δ.2
      refine ⟨hle hγ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.schemes_curves_eq_lem_248 _ hγ p hp, ((complex_analytic_mem_lem_50 g _).2 _ ((hcov.mem p hp).2 _ hγ)).2.1⟩
    · have := hk Y
      rw [show A.map (Rat.cast : ℚ → ℚ) = A from by ext; simp] at this
      rw [this, ← Finset.sum_coe_sort, ← s.equivFin.symm.sum_comp]
      rfl

end MatrixLinearNs2372.MatrixLinearNs1428
