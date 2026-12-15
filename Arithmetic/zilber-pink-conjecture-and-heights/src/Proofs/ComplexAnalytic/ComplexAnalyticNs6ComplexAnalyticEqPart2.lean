import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct
import Proofs.MatrixLinear.MatrixLinearNs1428SumEqMatrix
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixDerivEq
import Proofs.ComplexAnalytic.PPolynomialRingsNs712
set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6
open Matrix Complex Filter Topology Metric MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428
open OptimalSubvarieties.MatrixLinearNs1428.P

theorem complex_analytic_eq_lem_474 : IsComplexAnalyticEqPred60 := by
  intro val_fld_3594 G d e _ _ h S Γ hc hconn φ han hz p hp
  obtain ⟨r, hr, 𝓑, -, hB, hs⟩ := hc.loc p.1 (hc.mem p hp).1
  obtain ⟨-, -, σ, hσ, -⟩ := hs p hp (mem_ball_self hr)
  obtain ⟨h1, h2⟩ := hB σ hσ
  have hd : ∀ w ∈ ball p.1 r, DifferentiableAt ℝ (fun y => φ (y, σ y)) w := fun w hw =>
    (AnalyticAt.comp (f := fun y => (y, σ y)) (han _ (h2 w hw))
      (analyticAt_id.prod (h1 w hw).restrictScalars)).differentiableAt
  have h0 : Set.EqOn (fderiv ℝ fun y => φ (y, σ y)) 0 (ball p.1 r) := fun w hw => ContinuousLinearMap.ext fun z => by
    have hl : AnalyticAt ℂ (fun t : ℂ => w + t • z) 0 := by fun_prop
    have e0 : w + (0 : ℂ) • z = w := by simp
    have hw' : w + (0 : ℂ) • z ∈ ball p.1 r := by rwa [e0]
    have h3 := hz (fun t => (w + t • z, σ (w + t • z))) (hl.prod (AnalyticAt.comp_of_eq (h1 w hw) hl e0))
      ((hl.continuousAt.eventually (isOpen_ball.mem_nhds hw')).mono fun t ht => h2 _ ht)
    have h4 : HasFDerivAt (fun t : ℂ => w + t • z) (((ContinuousLinearMap.id ℂ ℂ).smulRight z).restrictScalars ℝ) 0 :=
      (((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).smul_const z).const_add w).restrictScalars ℝ
    have h5 := (HasFDerivAt.comp (f := fun t : ℂ => w + t • z) 0 (hd _ hw').hasFDerivAt h4).fderiv
    rw [show (fun t : ℂ => φ (w + t • z, σ (w + t • z))) = (fun y => φ (y, σ y)) ∘ fun t : ℂ => w + t • z from rfl,
      h5] at h3
    simpa using h3
  have key := val_fld_3594 G d e h S Γ hc hconn (fun q => ((φ q - φ (p.1, σ p.1) : ℝ) : ℂ))
    (fun q hq => (ofRealCLM.analyticAt _).comp ((han q hq).sub analyticAt_const))
    ⟨p.1, σ, (h1 _ (mem_ball_self hr)).continuousAt, Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw =>
      ⟨h2 w hw, by
        rw [isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (fun w hw => (hd w hw).differentiableWithinAt) h0 hw (mem_ball_self hr), sub_self, ofReal_zero]⟩⟩
  intro q hq
  rw [sub_eq_zero.1 (ofReal_eq_zero.1 (key p hp)), sub_eq_zero.1 (ofReal_eq_zero.1 (key q hq))]

theorem matrix_linear_exists_of_poly_lem : IsPolyDiffExistsPred := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.core_arithmetic_prop_of_prime_lem_8
  have g1 : PolynomialRingsNs712 fun u => ‖(β u).1‖ := abs_le_of_exp_lem fun u hu => (hC u hu).1
  have g2 : PolynomialRingsNs712 fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := abs_le_of_exp_lem fun u hu => (hC u hu).2
  have coreArithmeticDef_2204 : ∀ j, PolynomialRingsNs712 fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((card_sum_mem_lem_68 (Finset.range (Q.P j).natDegree) _ fun i => mvpoly_poly_norm_eq_lem_10 g1 ((Q.P j).coeff i)).mul
      ((mvpoly_poly_norm_eq_lem_10 g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (abs_eq_lem_242 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := norm_sum_le_lem_58 (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.matrix_linear_eq_lem_6810 u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := card_sum_mem_lem_68 Finset.univ _ fun j : m => coreArithmeticDef_2204 (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := coreArithmeticDef_2204 (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem matrix_linear_eq_lem_12918 : IsPolynomialRingsEqPred248 := by
  intro c1 val_fld_4870 val_fld_2770 val_fld_6070 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 val_fld_4210 val_fld_5112 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, diff_det_eq_of_matrix_lem_6, matrix_linear_le_lem_796, h_step_hyp_18406, h_step_hyp_23160⟩ := val_fld_6070 g m d1 d2 U v1 C α ρ a X
  have core_arithmetic_eq_lem_23628 := val_fld_2770 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨core_arithmetic_eq_lem_20322, hu2, hsum, h_lin_indep_hyp_32, hmem⟩ := mvpoly_poly_eq_lem_1986 (d1 ⊕ d2) (PolynomialRingsNs1822 g) X.c a X.Δ X.D X.abs_ne_zero_of_mvpoly_poly_lem_22 han diff_det_eq_of_matrix_lem_6 matrix_linear_le_lem_796 h_step_hyp_18406
  have hw0 : a core_arithmetic_eq_lem_20322 ∈ X.D := X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a core_arithmetic_eq_lem_20322), w ∈ X.D := X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956.mem_nhds hw0
  have h_eq_hyp_7448 := polynomial_rings_eq_lem_4406 (d1 ⊕ d2) (PolynomialRingsNs1822 g) X.c X.D _ X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956 X.abs_ne_zero_of_mvpoly_poly_lem_22.conv han diff_det_eq_of_matrix_lem_6 hmem ⟨a core_arithmetic_eq_lem_20322, hw0, matrix_linear_le_lem_796 core_arithmetic_eq_lem_20322 hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → TensorLiouvilleUltraNs g (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) := fun w => (X.s w, fun e => X.artinGaloisDef_1108 w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.card_ne_zero_of_mvpoly_poly_lem w hw).prod (analyticAt_pi_iff.2 fun e => X.convexMeasureDef_704 e.1 e.2 w hw)
  have h_exists_hyp_20 : ∀ w ∈ X.D, CoreArithmeticOneNs U X.Q w (σ w) := fun w hw =>
    ⟨(X.mvpoly_poly_exists_lem_76 w hw).1, C.sub (X.matrix_linear_eventually_lem_18 w hw).1, fun j => by
      have := (X.mvpoly_poly_exists_lem_76 w hw).2 j
      rw [← (core_arithmetic_eq_lem_23628 w hw).1] at this
      exact this⟩
  have h_coeff_eq_hyp_48 : ∀ w ∈ X.D, (w, σ w) ∈ IsMvpolyPolyAbsEventuallyPred U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956.mem_nhds hw) h_exists_hyp_20⟩
  obtain ⟨Γ, hΓ, hcov⟩ := val_fld_4870 g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a core_arithmetic_eq_lem_20322, σ (a core_arithmetic_eq_lem_20322)) (h_coeff_eq_hyp_48 _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U X.Q) (a core_arithmetic_eq_lem_20322, σ (a core_arithmetic_eq_lem_20322)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.abs_ne_zero_of_mvpoly_poly_lem_22.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a core_arithmetic_eq_lem_20322, σ (a core_arithmetic_eq_lem_20322))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_coeff_eq_hyp_48 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have h_step_hyp_61992 : ∀ p ∈ connectedComponentIn (IsMvpolyPolyAbsEventuallyPred U X.Q) (a core_arithmetic_eq_lem_20322, σ (a core_arithmetic_eq_lem_20322)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_coeff_eq_hyp_48 _ hw0)
  have hg0 : IsAnalyticMatrixMatrixEqPred ℂ X.artinGaloisDef_1108 {a core_arithmetic_eq_lem_20322} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.convexMeasureDef_704 i j _ hw0
  have core_arithmetic_eq_lem_15176 : ∀ i : d2, ev (α core_arithmetic_eq_lem_20322) (artinGaloisDef_26 X.c (.inr i) (a core_arithmetic_eq_lem_20322)) = 0 := fun i => by
    have hz := (core_arithmetic_eq_lem_23628 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_step_hyp_23160 _ hw0 _ hz.2, ← (X.val core_arithmetic_eq_lem_20322 hu2).1]
    exact val_fld_4210 g _ X.artinGaloisDef_1108 X.σ _ _ hg0 (X.analytic_fld_4 _ hw0) (hD.mono fun w hw => (core_arithmetic_eq_lem_23628 w hw).2.1) (X.matrix_linear_eventually_lem_18 _ hw0).2.1 hz.1
  obtain ⟨E, hE, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := val_fld_5112 g d1 d2 (α core_arithmetic_eq_lem_20322) (fun i => artinGaloisDef_26 X.c i (a core_arithmetic_eq_lem_20322))
    (fun i => deriv (fun t => a t i) core_arithmetic_eq_lem_20322) core_arithmetic_eq_lem_15176 hsum (X.polynomial_rings_eq_lem_5700 core_arithmetic_eq_lem_20322 hu2)
  refine ⟨core_arithmetic_eq_lem_20322, hu2, _, Γ, _, E, hΓ, hcov, hconn, h_step_hyp_61992, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, h_lin_indep_hyp_32, ?_, hE, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.artinGaloisDef_1108 (a core_arithmetic_eq_lem_20322) hcov hconn.isPreconnected hΓ h_step_hyp_61992 (X.card_ne_zero_of_mvpoly_poly_lem _ hw0).continuousAt hg0
    (by rw [X.val_prod_le_lem core_arithmetic_eq_lem_20322 hu2]; exact (X.val core_arithmetic_eq_lem_20322 hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.matrix_linear_eventually_lem_18 w hw).1, h_eq_hyp_7448 w hw⟩)

theorem complex_analytic_eq_lem_960 : IsComplexAnalyticEqPred172 := by
  intro fill f2 g m _ U n P i h S Γ hP hind halg hΓ hcov ⟨p0, hp0⟩ hS z hz h0
  obtain ⟨hnorm, h_lin_indep_not_hyp⟩ := f2 m n P i hP hind halg
  have hloc : ∀ polynomial_rings_lt_lem_158, MvPolynomial.eval polynomial_rings_lt_lem_158 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((Fin n → ℂ) → m → ℂ), 𝓑.Finite ∧
      (∀ φ ∈ 𝓑, AnalyticOnNhd ℂ φ (ball polynomial_rings_lt_lem_158 r) ∧
        ∀ w ∈ ball polynomial_rings_lt_lem_158 r, φ w ∈ (fun p : WittSubspaceNs134 g (Fin n) Empty => U.x p.2.1) '' S ∧ φ w ∘ i = w) ∧
      ∀ y ∈ (fun p : WittSubspaceNs134 g (Fin n) Empty => U.x p.2.1) '' S, y ∘ i ∈ ball polynomial_rings_lt_lem_158 r → ∃ φ ∈ 𝓑, φ (y ∘ i) = y := by
    intro polynomial_rings_lt_lem_158 hw0
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hcov.loc polynomial_rings_lt_lem_158 hw0
    refine ⟨r, hr, (fun σ w => U.x (σ w).1) '' 𝓑, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2⟩ := hB σ hσ
      exact ⟨fun w hw => AnalyticAt.comp (f := fun y => (σ y).1) (U.matrix_linear_eq_lem_6810 _ (hS _ (h2 w hw)).1)
        (analyticAt_fst.comp (h1 w hw)), fun w hw => ⟨⟨_, h2 w hw, rfl⟩, (hS _ (h2 w hw)).2.2⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ hy
      simp only [(hS p hp).2.2] at hy ⊢
      obtain ⟨γ, hγ, σ, hσ, h1⟩ := hc p hp hy
      refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [h1]
      exact (U.schemes_curves_eq_lem_248 γ (hΓ hγ) _ (hS _ ((hB σ hσ).2 _ hy)).1).2.symm
  set A := (fun p : WittSubspaceNs134 g (Fin n) Empty => U.x p.2.1) '' S with hA
  have h_card_le_hyp_46 : ∀ y ∈ A, y ∈ MvPolynomial.zeroLocus ℂ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hS p hp).2.1
  have hci : Continuous fun y : m → ℂ => y ∘ i := continuous_pi fun k => continuous_apply (i k)
  refine fill m P (MvPolynomial.rename i h) n A hP (le_antisymm (fun f hf => ?_) fun f hf y hy => h_card_le_hyp_46 y hy f hf)
    h_lin_indep_not_hyp (fun x hx hh => ?_) (fun x hx hh => ?_) z hz (by rwa [MvPolynomial.eval_rename])
  · by_contra hf'
    obtain ⟨R, hR, h_step_hyp_14068⟩ := hnorm f hf'
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc p0.1 (hcov.mem p0 hp0).1
    obtain ⟨φ, hφ, -⟩ := hc _ ⟨p0, hp0, rfl⟩ (by simp only [(hS p0 hp0).2.2]; exact mem_ball_self hr)
    have := (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ p0.1) (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => by
        obtain ⟨h1, h2⟩ := (hB φ hφ).2 w hw
        have := h_step_hyp_14068 _ (h_card_le_hyp_46 _ h1) (hf _ h1)
        rwa [h2] at this)
    exact hR (MvPolynomial.funext fun w => by simpa using this (Set.mem_univ w))
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hloc _ hh
    by_contra hxA
    have h1 : ∀ᶠ y in 𝓝 x, ∀ φ ∈ 𝓑, φ (y ∘ i) - y ≠ 0 := (eventually_all_finite hfin).2 fun φ hφ =>
      ((ContinuousAt.comp (f := fun y : m → ℂ => y ∘ i) ((hB φ hφ).1 _ (mem_ball_self hr)).continuousAt
        hci.continuousAt).sub continuousAt_id).eventually_ne fun h2 =>
          hxA (by
            have h3 : φ (x ∘ i) = x := sub_eq_zero.1 h2
            exact h3 ▸ ((hB φ hφ).2 _ (mem_ball_self hr)).1)
    obtain ⟨y, hy, h2, h3⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (h1.and (hci.continuousAt.eventually (ball_mem_nhds _ hr)))).exists
    obtain ⟨φ, hφ, h4⟩ := hc y hy h3
    exact h2 φ hφ (sub_eq_zero.2 h4)
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc _ hh
    obtain ⟨φ, hφ, h1⟩ := hc x hx (mem_ball_self hr)
    have hb : ∀ w ∈ ball (0 : Fin n → ℂ) r, x ∘ i + w ∈ ball (x ∘ i) r := fun w hw => by simpa using hw
    have hd : ∀ w ∈ ball (0 : Fin n → ℂ) r, DifferentiableAt ℂ (fun w => φ (x ∘ i + w)) w := fun w hw =>
      ((hB φ hφ).1 _ (hb w hw)).differentiableAt.comp w (by fun_prop)
    refine ⟨fun w => φ (x ∘ i + w), r, hr, by simpa using h1, fun w hw => (hd w hw).differentiableWithinAt, ?_,
      fun w hw => ((hB φ hφ).2 _ (hb w hw)).1⟩
    have h2 : ∀ a k, fderiv ℂ (fun w => φ (x ∘ i + w)) 0 a (i k) = a k := fun a k => by
      have h3 := hasFDerivAt_pi'.1 (hd 0 (mem_ball_self hr)).hasFDerivAt (i k)
      have h4 : HasFDerivAt (fun w : Fin n → ℂ => φ (x ∘ i + w) (i k))
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).hasFDerivAt.const_add (x (i k))).congr_of_eventuallyEq
          (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => congrFun ((hB φ hφ).2 _ (hb w hw)).2 k)
      exact congrArg (fun L => L a) (h3.unique h4)
    intro a a' prop_fld_1970
    funext k
    rw [← h2 a k, prop_fld_1970, h2]

theorem complex_analytic_eq_lem_598 : IsComplexAnalyticEqPred242 := by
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
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    linear_recurrence_eq_lem_836 g m U _ P i Q.h _ Γ hP h_inj_hyp_40 (fun j => ⟨R j, hR j, h_step_hyp_14068 j⟩) hΓ hcov hconn.nonempty hS⟩


theorem core_arithmetic_eq_lem_19600 : IsComplexAnalyticEqPred262 := by
  intro _ g d _ artinGaloisDef_1108 σ w z hg hσ hf hd h0
  have hT : ∀ i j, AnalyticAt ℂ (fun v : complexAnalyticDef_90 g => g.WittSubspaceNs282.map (MvPolynomial.eval v) i j) (σ w) := fun i j =>
    AnalyticAt.aeval_mvPolynomial (fun q => analyticAt_pi_iff.1 analyticAt_id q) _
  have hT' : ∀ i j, AnalyticAt ℂ (fun y => g.WittSubspaceNs282.map (MvPolynomial.eval (σ y)) i j) w := fun i j =>
    AnalyticAt.comp (f := σ) (hT i j) hσ
  have hc : ∀ (A : AbelianHeightsNs14 g ℂ) i j, AnalyticAt ℂ (fun _ : d → ℂ => A i j) w := fun _ _ _ => analyticAt_const
  have c0 : ∀ A : AbelianHeightsNs14 g ℂ, convexMeasureDef_96 ℂ (fun _ : d → ℂ => A) w z = 0 := fun A => by ext i j; simp [convexMeasureDef_96]
  have h1 := (complex_analytic_eq_of_matrix_lem_34 (𝕜 := ℂ) hf z).trans (c0 0)
  have h2 : convexMeasureDef_96 ℂ (fun y => g.WittSubspaceNs282.map (MvPolynomial.eval (σ y))) w z = 0 := by
    rw [deriv_eq_of_diff_matrix_lem_4 (f := fun v : complexAnalyticDef_90 g => g.WittSubspaceNs282.map (MvPolynomial.eval v)) (fun i j => (hT i j).differentiableAt)
      hσ.differentiableAt, h0]
    ext i j
    simp [convexMeasureDef_96]
  rw [matrix_linear_eq_of_matrix_lem_1342 (matrix_linear_eq_of_matrix_lem_238 (matrix_linear_eq_of_matrix_lem_238 (hc _) hT') fun i j => hg i j w rfl) (hc _), matrix_linear_eq_of_matrix_lem_1342 (matrix_linear_eq_of_matrix_lem_238 (hc _) hT')
    fun i j => hg i j w rfl, matrix_linear_eq_of_matrix_lem_1342 (hc _) hT', c0, c0, h2] at h1
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h1
  set a := g.WittSubspaceNs282.map (MvPolynomial.eval (σ w))
  set b := g.MatrixLinearNs1262.map (MvPolynomial.eval (σ w))
  have hab : a * b = 1 := by rw [← Matrix.map_mul, g.inv.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 : (1 - g.E) * (a * artinGaloisDef_1108 w) * g.E = 0 := by rw [← Matrix.mul_assoc]; exact hf.self_of_nhds
  have h4 : a * artinGaloisDef_1108 w * ((artinGaloisDef_1108 w)⁻¹ * b) = 1 := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hd.isUnit, hab]
  have hE := g.inv.2
  generalize a * artinGaloisDef_1108 w = m at h3 h4
  generalize hm' : (artinGaloisDef_1108 w)⁻¹ * b = m' at h4
  have h5 : m * g.E = g.E * m * g.E := by rwa [sub_mul, sub_mul, one_mul, sub_eq_zero] at h3
  have core_arithmetic_eq_lem_23628 : (g.E * m' * g.E + (1 - g.E)) * (g.E * m * g.E + (1 - g.E)) = 1 := by
    have e1 : g.E * m' * g.E * (g.E * m * g.E) = g.E := by
      rw [Matrix.mul_assoc (g.E * m'), ← Matrix.mul_assoc g.E, ← Matrix.mul_assoc g.E, hE, ← h5, Matrix.mul_assoc,
        ← Matrix.mul_assoc m', mul_eq_one_comm.1 h4, Matrix.one_mul, hE]
    rw [add_mul, mul_add, e1]
    simp only [mul_add, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc g.E g.E]
    abel
  have h7 : m * (g.E * m' * g.E) = g.E := by
    have := congrArg (· * g.E) (mul_eq_one_comm.1 core_arithmetic_eq_lem_23628)
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc g.E g.E,
      sub_self, add_zero] at this
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h5]
    simpa only [Matrix.mul_assoc] using this
  have h_dvd_hyp_98 : m' * g.E = g.E * (m' * g.E) := by
    conv_lhs => rw [← h7, ← Matrix.mul_assoc, mul_eq_one_comm.1 h4, Matrix.one_mul, Matrix.mul_assoc]
  show (1 - g.E) * a * (convexMeasureDef_96 ℂ artinGaloisDef_1108 w z * (artinGaloisDef_1108 w)⁻¹) * b * g.E = 0
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ b, hm', Matrix.mul_assoc, h_dvd_hyp_98, ← Matrix.mul_assoc, h1, Matrix.zero_mul]

end PureShimura.ComplexAnalyticNs6
