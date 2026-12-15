import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

private lemma complex_analytic_eq_of_cont_lem {d : Type} [IsEmpty d] {D : Set ℂ} (hD : IsPreconnected D)
    {ξ : ℂ → d → ℂ} {φ : ℂ → ℂ} (hφ : ContinuousOn φ D) (h : ComplexAnalyticNs22 D ξ φ) {w w' : ℂ}
    (hw : w ∈ D) (hw' : w' ∈ D) : φ w = φ w' := by
  obtain ⟨P, hP, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  let e : d → ℂ := isEmptyElim
  have hξ : ∀ v, ξ v = e := fun v => Subsingleton.elim _ _
  have hinj : Function.Injective (MvPolynomial.eval e : MvPolynomial d ℂ →+* ℂ) := by
    intro x y hxy
    rw [MvPolynomial.eq_C_of_isEmpty x, MvPolynomial.eq_C_of_isEmpty y] at hxy ⊢
    simpa using hxy
  have hq : P.map (MvPolynomial.eval e) ≠ 0 := by
    intro hq
    apply hP
    apply Polynomial.map_injective _ hinj
    simpa using hq
  have hmaps : Set.MapsTo φ D ((P.map (MvPolynomial.eval e)).roots.toFinset : Set ℂ) := by
    intro v core_arithmetic_eq_lem_15176
    have := matrix_linear_eq_of_mvpoly_poly_lem_12 v core_arithmetic_eq_lem_15176
    rw [zmodDef_250, hξ v] at this
    simpa [Polynomial.mem_roots hq] using this
  exact hD.constant_of_mapsTo (Set.Finite.isDiscrete (Finset.finite_toSet _)) hφ hmaps hw hw'

theorem complex_analytic_eq_lem_390 : IsComplexAnalyticEqPred294 := by
  intro n1 val_fld_1828 val_fld_1404 val_fld_4862 g m _ U α C hα hnc
  classical
  obtain ⟨r, hr, h_step_hyp_63444⟩ := hα.exists_ball_analyticOnNhd
  obtain ⟨ε, hε, h_sqrt_le_hyp_52⟩ := Metric.mem_nhds_iff.1
    (hα.continuousAt.preimage_mem_nhds (C.isOpen.mem_nhds C.mem))
  set ρ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  set D : Set ℂ := ball 0 ρ
  have h_step_hyp_34138 : AnalyticOnNhd ℂ α D := h_step_hyp_63444.mono (ball_subset_ball (min_le_left _ _))
  have h_le_hyp_4372 : Set.MapsTo α D C.W := fun u hu => h_sqrt_le_hyp_52 (ball_subset_ball (min_le_right _ _) hu)
  have h_step_hyp_48892 : IsOpen D := isOpen_ball
  have h_step_hyp_37380 : IsPreconnected D := (convex_ball 0 ρ).isPreconnected
  have h_mvpoly_poly_hyp_170 : (0 : ℂ) ∈ D := mem_ball_self hρ
  have h_finrank_ne_zero_hyp_2 : D.Nonempty := ⟨0, h_mvpoly_poly_hyp_170⟩
  have hxW : ∀ j, AnalyticOnNhd ℂ (fun v => U.x v j) C.W := fun j =>
    (analyticOnNhd_pi_iff.1 (U.matrix_linear_eq_lem_6810.mono C.sub)) j
  have h_step_hyp_4492 : ∀ p, AnalyticOnNhd ℂ (fun u => α u p) D := fun p => analyticOnNhd_pi_iff.1 h_step_hyp_34138 p
  have h_analytic_hyp : ∀ j, AnalyticOnNhd ℂ (fun u => U.x (α u) j) D := fun j => (hxW j).comp h_step_hyp_34138 h_le_hyp_4372
  let F : ℂ → complexAnalyticDef_106 g ⊕ complexAnalyticDef_106 g → ℂ := fun u => Sum.elim (α u) (fun p => U.x (α u) (C.f p))
  have hF : ∀ i, AnalyticOnNhd ℂ (fun u => F u i) D := by
    rintro (p | p)
    · exact h_step_hyp_4492 p
    · exact h_analytic_hyp (C.f p)
  let MatrixLinearNs1836 : ℂ → PolynomialRingsNs1822 g × PolynomialRingsNs1822 g → ℂ := fun u e => C.G (α u) e.1 e.2
  have hGf : ∀ e, AnalyticOnNhd ℂ (fun u => MatrixLinearNs1836 u e) D := by
    intro e u hu
    have hW := h_le_hyp_4372 hu
    have hμ : AnalyticAt ℂ (fun u => (C.μ (α u))⁻¹) u :=
      ((C.analytic_fld_6 _ hW).comp (h_step_hyp_34138 u hu)).inv (C.ne _ hW).1
    have hG : AnalyticAt ℂ (fun u => C.IsPrimeAbsMemPred (α u) e.1 e.2) u :=
      (C.val_fld_4678 e.1 e.2 _ (C.sub hW)).comp (h_step_hyp_34138 u hu)
    have h_eq_hyp_9734 : (fun u => MatrixLinearNs1836 u e) = fun u => (C.μ (α u))⁻¹ * C.IsPrimeAbsMemPred (α u) e.1 e.2 := by
      funext u
      simp [MatrixLinearNs1836, ComplexAnalyticNs122.G]
    rw [h_eq_hyp_9734]
    exact hμ.mul hG
  obtain ⟨s, h_step_hyp_34910, h_step_hyp_25876⟩ := (val_fld_4862 ℂ (complexAnalyticDef_106 g ⊕ complexAnalyticDef_106 g) D F).1 h_finrank_ne_zero_hyp_2
  have hFs : AnalyticOnNhd ℂ (fun u (i : s) => F u i.1) D :=
    analyticOnNhd_pi_iff.2 fun i => hF i.1
  have coeff_ne_zero_of_val_lem : Nonempty s := by
    rcases s.eq_empty_or_nonempty with h | h
    · exfalso
      subst h
      apply hnc
      filter_upwards [h_step_hyp_48892.mem_nhds h_mvpoly_poly_hyp_170] with u hu
      funext p
      exact complex_analytic_eq_of_cont_lem h_step_hyp_37380 (h_step_hyp_4492 p).continuousOn (h_step_hyp_25876 (.inl p)) hu h_mvpoly_poly_hyp_170
    · exact h.to_subtype
  obtain ⟨t, h_step_hyp_59332, h_step_hyp_62306⟩ := (val_fld_4862 ℂ (PolynomialRingsNs1822 g × PolynomialRingsNs1822 g) D MatrixLinearNs1836).2 s (fun u (i : s) => F u i.1) h_step_hyp_34910
  refine ⟨s, t, ρ, fun u => Sum.elim (fun i : s => F u i.1) (fun i : t => MatrixLinearNs1836 u i.1),
    ⟨hρ, h_step_hyp_34138, h_le_hyp_4372, ?_, h_step_hyp_59332, coeff_ne_zero_of_val_lem, fun p => h_step_hyp_25876 (.inl p), ?_, fun i j => h_step_hyp_62306 (i, j)⟩,
    (n1 s).2 D _ h_step_hyp_37380 hFs h_step_hyp_34910 0 h_mvpoly_poly_hyp_170⟩
  · refine analyticOnNhd_pi_iff.2 ?_
    rintro (i | i)
    · exact hF i.1
    · exact hGf i.1
  · intro j
    obtain ⟨R, ⟨v0, ⟨u0, hu0, rfl⟩, h_step_hyp_14068⟩, hR⟩ :=
      val_fld_1828 (complexAnalyticDef_106 g) C.W (α '' D) (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen
        (analyticOnNhd_pi_iff.2 fun p => hxW (C.f p)) C.artin_galois_eq_lem_7100 (hxW j).continuousOn (C.abs_eq_lem_1334 j)
        (Set.image_subset_iff.2 h_le_hyp_4372) (h_finrank_ne_zero_hyp_2.image α)
    exact val_fld_1404 ℂ s (complexAnalyticDef_106 g) D (fun u (i : s) => F u i.1) (fun u p => U.x (α u) (C.f p))
      (fun u => U.x (α u) j) R h_step_hyp_48892 h_step_hyp_37380 (fun i => hF i.1)
      (fun k => ⟨hF (.inr k), h_step_hyp_25876 (.inr k)⟩) ⟨u0, hu0, h_step_hyp_14068⟩
      (fun u hu => hR (α u) ⟨u, hu, rfl⟩)

end PureShimura.ComplexAnalyticNs6
