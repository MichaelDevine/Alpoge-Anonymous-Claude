module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart3
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart31
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Filter Topology

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_78 {σ : Type} [Fintype σ] {n : WithTop ℕ∞}
    (p : MvPolynomial σ ℂ) : ContDiff ℂ n (fun x : σ → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem coeff_nat_deg_mem_of_mvpoly_poly_lem_10 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    mvpolyPolyMvpolyDef_266 F s y = ∑ i ∈ Finset.range (F.natDegree + 1), eval s (F.coeff i) * y ^ i := by
  unfold mvpolyPolyMvpolyDef_266
  rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_398 {d : ℕ} {n : WithTop ℕ∞}
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F p.1 p.2) := by
  simp_rw [coeff_nat_deg_mem_of_mvpoly_poly_lem_10]
  exact ContDiff.sum fun i _ => ((polynomial_rings_eq_of_mvpoly_poly_lem_78 _).comp contDiff_fst).mul (contDiff_snd.pow i)

private theorem mvpoly_poly_deriv_eq_lem_164 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y t : ℂ) :
    fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F p.1 p.2) (s, y) (0, t) =
      t * (F.map (MvPolynomial.eval s)).derivative.eval y := by
  have hF : HasFDerivAt (fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F p.1 p.2)
      (fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F p.1 p.2) (s, y)) (s, y) :=
    ((polynomial_rings_eq_of_mvpoly_poly_lem_398 (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  have hl : HasDerivAt (fun z : ℂ => (s, z)) ((0 : Fin d → ℂ), (1 : ℂ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
  have h2 : HasDerivAt ((fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F p.1 p.2) ∘ fun z => (s, z))
      ((F.map (MvPolynomial.eval s)).derivative.eval y) y := by
    simpa only [Function.comp_def, mvpolyPolyMvpolyDef_266] using
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s)) y
  have h1 := (hF.comp_hasDerivAt y hl).unique h2
  have ht : ((0 : Fin d → ℂ), t) = t • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
  rw [ht, map_smul, smul_eq_mul, h1]

private theorem finrank_prop_of_mvpoly_poly_lem {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} (𝒢 : PolynomialRingsNs2284 ι d) (hpres : 𝒢.IsPresentation P h)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E) (hV : IsOpen V) (hw₀ : w₀ ∈ V)
    (hΦ : ContDiffOn ℂ 1 Φ V) (hinj : Function.Injective (fderiv ℂ Φ w₀))
    (IsConvexMeasureExistsPred82 : ∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) (hdisc : eval (𝒢.combinatorics_graph_eq_of_finrank_lem (Φ w₀)) 𝒢.matrix_linear_eq_lem_10600 ≠ 0) :
    Module.finrank ℂ E ≤ d := by
  obtain ⟨-, -, -, -, -, hF, hnum, -, hsep⟩ := hpres
  have hVn : V ∈ 𝓝 w₀ := hV.mem_nhds hw₀
  have h_step_hyp_10212 : ContDiff ℂ 1 𝒢.combinatorics_graph_eq_of_finrank_lem := contDiff_pi.2 fun j => polynomial_rings_eq_of_mvpoly_poly_lem_78 (𝒢.coord j)
  have h_step_hyp_38142 : ContDiff ℂ 1 (fun x : ι → ℂ => eval x 𝒢.sep) := polynomial_rings_eq_of_mvpoly_poly_lem_78 _
  have h_step_hyp_4078 : ContDiffAt ℂ 1 Φ w₀ := hΦ.contDiffAt hVn
  have h_step_hyp_29972 : HasFDerivAt Φ (fderiv ℂ Φ w₀) w₀ := (h_step_hyp_4078.differentiableAt one_ne_zero).hasFDerivAt
  set Φ' := fderiv ℂ Φ w₀
  set c : E → Fin d → ℂ := fun w => 𝒢.combinatorics_graph_eq_of_finrank_lem (Φ w)
  set σ : E → ℂ := fun w => eval (Φ w) 𝒢.sep
  set s₀ := 𝒢.combinatorics_graph_eq_of_finrank_lem (Φ w₀)
  set y₀ := eval (Φ w₀) 𝒢.sep
  have hc' : HasFDerivAt c ((fderiv ℂ 𝒢.combinatorics_graph_eq_of_finrank_lem (Φ w₀)).comp Φ') w₀ :=
    ((h_step_hyp_10212.differentiable one_ne_zero _).hasFDerivAt).comp w₀ h_step_hyp_29972
  set c' := (fderiv ℂ 𝒢.combinatorics_graph_eq_of_finrank_lem (Φ w₀)).comp Φ'
  have hσ' : HasFDerivAt σ ((fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ') w₀ :=
    ((h_step_hyp_38142.differentiable one_ne_zero _).hasFDerivAt).comp w₀ h_step_hyp_29972
  set σ' := (fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ'
  have hgd : HasFDerivAt (fun w => (c w, σ w)) (c'.prod σ') w₀ := hc'.prodMk hσ'
  have h_inj_hyp_284 : Function.Injective c' := by
    rw [injective_iff_map_eq_zero]
    intro v core_arithmetic_eq_lem_15176
    set G := fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 𝒢.eqn p.1 p.2 with h_step_hyp_17858
    have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
      ((polynomial_rings_eq_of_mvpoly_poly_lem_398 (n := 1) 𝒢.eqn).differentiable one_ne_zero _).hasFDerivAt
    have h1 := hG.comp w₀ hgd
    have h0 : HasFDerivAt (G ∘ fun w => (c w, σ w)) (0 : E →L[ℂ] ℂ) w₀ :=
      (hasFDerivAt_const (0 : ℂ) w₀).congr_of_eventuallyEq
        (eventually_of_mem hVn fun w hw => hF _ (IsConvexMeasureExistsPred82 w hw))
    have h2 := congrArg (fun L : E →L[ℂ] ℂ => L v) (h1.unique h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, core_arithmetic_eq_lem_15176,
      zero_apply] at h2
    rw [h_step_hyp_17858, mvpoly_poly_deriv_eq_lem_164] at h2
    have diff_deriv_eq_lem_12 : (𝒢.eqn.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
      (hsep _ hdisc).eval₂_derivative_ne_zero (RingHom.id ℂ) (hF _ (IsConvexMeasureExistsPred82 w₀ hw₀))
    have h_step_hyp_22064 : σ' v = 0 := (mul_eq_zero.1 h2).resolve_right diff_deriv_eq_lem_12
    apply hinj
    rw [map_zero]
    funext i
    set ArtinGaloisNs1534 := fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) p.1 p.2
    have h_step_hyp_31806 : HasFDerivAt ArtinGaloisNs1534 (fderiv ℂ ArtinGaloisNs1534 (s₀, y₀)) (s₀, y₀) :=
      ((polynomial_rings_eq_of_mvpoly_poly_lem_398 (n := 1) (𝒢.coreArithmeticDef_472 i)).differentiable one_ne_zero _).hasFDerivAt
    have hR := h_step_hyp_31806.comp w₀ hgd
    have hD : HasFDerivAt (fun w => eval (c w) 𝒢.matrix_linear_eq_lem_10600)
        ((fderiv ℂ (fun s : Fin d → ℂ => eval s 𝒢.matrix_linear_eq_lem_10600) s₀).comp c') w₀ :=
      (((polynomial_rings_eq_of_mvpoly_poly_lem_78 (n := 1) 𝒢.matrix_linear_eq_lem_10600).differentiable one_ne_zero _).hasFDerivAt).comp
        w₀ hc'
    have hL := hD.mul (hasFDerivAt_pi'.1 h_step_hyp_29972 i)
    have heq : (fun w => eval (c w) 𝒢.matrix_linear_eq_lem_10600 * Φ w i) =ᶠ[𝓝 w₀] fun w => ArtinGaloisNs1534 (c w, σ w) := by
      filter_upwards [hD.continuousAt.eventually_ne hdisc, hVn] with w h_deriv_hyp_20 hwV
      exact (hnum _ (IsConvexMeasureExistsPred82 w hwV) h_deriv_hyp_20).2 i
    have h3 := congrArg (fun L : E →L[ℂ] ℂ => L v) ((hL.congr_of_eventuallyEq heq.symm).unique hR)
    simp only [add_apply, smul_apply, Prod.mk_zero_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, core_arithmetic_eq_lem_15176, h_step_hyp_22064, map_zero, smul_eq_mul, mul_zero,
      add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) h_inj_hyp_284

public theorem cont_deriv_eq_lem_14 : MvpolyPolyIdealStruct52 := by
  intro ι _ P h d 𝒢 hP hpres E _ _ _ Φ V w₀ hV hw₀ hΦ hinj IsConvexMeasureExistsPred82 hcov
  have hfc : ContinuousOn (fderiv ℂ Φ) V := hΦ.continuousOn_fderiv_of_isOpen hV le_rfl
  have hU : V ∩ {w | Function.Injective (fderiv ℂ Φ w)} ∈ 𝓝 w₀ :=
    inter_mem (hV.mem_nhds hw₀) ((hfc.continuousAt (hV.mem_nhds hw₀)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hinj))
  obtain ⟨O, hO, hsub⟩ := hcov _ hU
  obtain ⟨x, h_eq_hyp_5250, h_step_hyp_54742, hxd⟩ := mem_closure_iff_nhds.1
    (polynomial_rings_eq_lem_5800 ι P h d 𝒢 hP hpres (IsConvexMeasureExistsPred82 w₀ hw₀)) O hO
  obtain ⟨w, ⟨hwV, h_inj_hyp_256⟩, rfl⟩ := hsub ⟨h_step_hyp_54742, h_eq_hyp_5250⟩
  exact finrank_prop_of_mvpoly_poly_lem 𝒢 hpres Φ V w hV hwV hΦ h_inj_hyp_256 IsConvexMeasureExistsPred82 hxd

end Arithmetic2.AbelianHeights
