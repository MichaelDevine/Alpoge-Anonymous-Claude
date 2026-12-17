module
public import Proofs.MvPolynomial.MvpolyPolyMatrix77
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial Filter Topology

private theorem complex_eval_of_mvpoly_lem {σ : Type} [Fintype σ] {n : WithTop ℕ∞}
    (p : MvPolynomial σ ℂ) : ContDiff ℂ n (fun x : σ → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem poly_coeff_of_mvpoly_lem_17 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    auxDef_8561 F s y = ∑ i ∈ Finset.range (F.natDegree + 1), eval s (F.coeff i) * y ^ i := by
  unfold auxDef_8561
  rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem complex_of_mvpoly_poly_lem_4 {d : ℕ} {n : WithTop ℕ∞}
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun p : (Fin d → ℂ) × ℂ => auxDef_8561 F p.1 p.2) := by
  simp_rw [poly_coeff_of_mvpoly_lem_17]
  exact ContDiff.sum fun i _ => ((complex_eval_of_mvpoly_lem _).comp contDiff_fst).mul (contDiff_snd.pow i)

private theorem mvpoly_complex_of_poly_lem {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y t : ℂ) :
    fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => auxDef_8561 F p.1 p.2) (s, y) (0, t) =
      t * (F.map (MvPolynomial.eval s)).derivative.eval y := by
  have hF : HasFDerivAt (fun p : (Fin d → ℂ) × ℂ => auxDef_8561 F p.1 p.2)
      (fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => auxDef_8561 F p.1 p.2) (s, y)) (s, y) :=
    ((complex_of_mvpoly_poly_lem_4 (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  have hl : HasDerivAt (fun z : ℂ => (s, z)) ((0 : Fin d → ℂ), (1 : ℂ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
  have h2 : HasDerivAt ((fun p : (Fin d → ℂ) × ℂ => auxDef_8561 F p.1 p.2) ∘ fun z => (s, z))
      ((F.map (MvPolynomial.eval s)).derivative.eval y) y := by
    simpa only [Function.comp_def, auxDef_8561] using
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s)) y
  have h1 := (hF.comp_hasDerivAt y hl).unique h2
  have ht : ((0 : Fin d → ℂ), t) = t • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
  rw [ht, map_smul, smul_eq_mul, h1]

private theorem nhds_of_complex_lem_8 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s₀ : Fin d → ℂ) (y₀ : ℂ) (hsep : (F.map (MvPolynomial.eval s₀)).Separable)
    (aux_sym_5102 : auxDef_8561 F s₀ y₀ = 0) :
    ∃ W ∈ 𝓝 (s₀, y₀), ∀ p ∈ W, ∀ q ∈ W, p.1 = q.1 → auxDef_8561 F p.1 p.2 = 0 →
      auxDef_8561 F q.1 q.2 = 0 → p = q := by
  set G := fun p : (Fin d → ℂ) × ℂ => auxDef_8561 F p.1 p.2 with h_step_15761
  set Ψ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun p => (p.1, G p)
  have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
    ((complex_of_mvpoly_poly_lem_4 (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  set L := (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ G (s₀, y₀))
  have hΨ : HasFDerivAt Ψ L (s₀, y₀) := hasFDerivAt_fst.prodMk hG
  have aux_sym_2511 : (F.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) aux_sym_5102
  have h_step_2308 : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hw
    have hu : u = 0 := congrArg Prod.fst hw
    subst hu
    have h2 : fderiv ℂ G (s₀, y₀) (0, t) = 0 := congrArg Prod.snd hw
    rw [h_step_15761, mvpoly_complex_of_poly_lem] at h2
    simp [(mul_eq_zero.1 h2).resolve_right aux_sym_2511]
  let e := ((L : (Fin d → ℂ) × ℂ →ₗ[ℂ] (Fin d → ℂ) × ℂ).linearEquivOfInjective h_step_2308
    rfl).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) = L :=
    ContinuousLinearMap.ext fun _ => rfl
  have hc : ContDiff ℂ 1 Ψ := contDiff_fst.prodMk (complex_of_mvpoly_poly_lem_4 F)
  have hs : HasStrictFDerivAt Ψ (e : (Fin d → ℂ) × ℂ →L[ℂ] (Fin d → ℂ) × ℂ) (s₀, y₀) :=
    hc.contDiffAt.hasStrictFDerivAt' (he ▸ hΨ) one_ne_zero
  refine ⟨(hs.toOpenPartialHomeomorph Ψ).source,
    (hs.toOpenPartialHomeomorph Ψ).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
    fun p hp q hq h1 hp0 aux_sym_2439 => (hs.toOpenPartialHomeomorph Ψ).injOn hp hq ?_⟩
  show Ψ p = Ψ q
  exact Prod.ext h1 (hp0.trans aux_sym_2439.symm)

public theorem aux_lem_6041 : mvpolyFinrankIdealDef_4 := by
  intro ι _ P h d 𝒢 hpres E _ _ _ hdim Φ V w₀ hV hw₀ hΦ hinj aux_sym_5944 hdisc
  obtain ⟨-, -, -, -, -, hF, hnum, -, hsep⟩ := hpres
  have hVn : V ∈ 𝓝 w₀ := hV.mem_nhds hw₀
  have h_step_8983 : ContDiff ℂ 1 𝒢.aux_sym_313 := contDiff_pi.2 fun j => complex_eval_of_mvpoly_lem (𝒢.coord j)
  have h_step_33682 : ContDiff ℂ 1 (fun x : ι → ℂ => eval x 𝒢.sep) := complex_eval_of_mvpoly_lem _
  have h_step_3591 : ContDiffAt ℂ 1 Φ w₀ := hΦ.contDiffAt hVn
  have h_step_26462 : HasFDerivAt Φ (fderiv ℂ Φ w₀) w₀ := (h_step_3591.differentiableAt one_ne_zero).hasFDerivAt
  set Φ' := fderiv ℂ Φ w₀
  set c : E → Fin d → ℂ := fun w => 𝒢.aux_sym_313 (Φ w)
  set σ : E → ℂ := fun w => eval (Φ w) 𝒢.sep
  set s₀ := 𝒢.aux_sym_313 (Φ w₀)
  set y₀ := eval (Φ w₀) 𝒢.sep
  have hc' : HasFDerivAt c ((fderiv ℂ 𝒢.aux_sym_313 (Φ w₀)).comp Φ') w₀ :=
    ((h_step_8983.differentiable one_ne_zero _).hasFDerivAt).comp w₀ h_step_26462
  set c' := (fderiv ℂ 𝒢.aux_sym_313 (Φ w₀)).comp Φ'
  have hσ' : HasFDerivAt σ ((fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ') w₀ :=
    ((h_step_33682.differentiable one_ne_zero _).hasFDerivAt).comp w₀ h_step_26462
  set σ' := (fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ'
  have hgd : HasFDerivAt (fun w => (c w, σ w)) (c'.prod σ') w₀ := hc'.prodMk hσ'
  have h_step_45030 : Function.Injective c' := by
    rw [injective_iff_map_eq_zero]
    intro v aux_sym_6589
    set G := fun p : (Fin d → ℂ) × ℂ => auxDef_8561 𝒢.eqn p.1 p.2 with h_step_15761
    have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
      ((complex_of_mvpoly_poly_lem_4 (n := 1) 𝒢.eqn).differentiable one_ne_zero _).hasFDerivAt
    have h1 := hG.comp w₀ hgd
    have h0 : HasFDerivAt (G ∘ fun w => (c w, σ w)) (0 : E →L[ℂ] ℂ) w₀ :=
      (hasFDerivAt_const (0 : ℂ) w₀).congr_of_eventuallyEq
        (eventually_of_mem hVn fun w hw => hF _ (aux_sym_5944 w hw))
    have h2 := congrArg (fun L : E →L[ℂ] ℂ => L v) (h1.unique h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, aux_sym_6589,
      zero_apply] at h2
    rw [h_step_15761, mvpoly_complex_of_poly_lem] at h2
    have aux_sym_2511 : (𝒢.eqn.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
      (hsep _ hdisc).eval₂_derivative_ne_zero (RingHom.id ℂ) (hF _ (aux_sym_5944 w₀ hw₀))
    have h_step_19508 : σ' v = 0 := (mul_eq_zero.1 h2).resolve_right aux_sym_2511
    apply hinj
    rw [map_zero]
    funext i
    set aux_sym_5294 := fun p : (Fin d → ℂ) × ℂ => auxDef_8561 (𝒢.aux_sym_1845 i) p.1 p.2
    have h_step_28050 : HasFDerivAt aux_sym_5294 (fderiv ℂ aux_sym_5294 (s₀, y₀)) (s₀, y₀) :=
      ((complex_of_mvpoly_poly_lem_4 (n := 1) (𝒢.aux_sym_1845 i)).differentiable one_ne_zero _).hasFDerivAt
    have hR := h_step_28050.comp w₀ hgd
    have hD : HasFDerivAt (fun w => eval (c w) 𝒢.aux_sym_8326)
        ((fderiv ℂ (fun s : Fin d → ℂ => eval s 𝒢.aux_sym_8326) s₀).comp c') w₀ :=
      (((complex_eval_of_mvpoly_lem (n := 1) 𝒢.aux_sym_8326).differentiable one_ne_zero _).hasFDerivAt).comp
        w₀ hc'
    have hL := hD.mul (hasFDerivAt_pi'.1 h_step_26462 i)
    have heq : (fun w => eval (c w) 𝒢.aux_sym_8326 * Φ w i) =ᶠ[𝓝 w₀] fun w => aux_sym_5294 (c w, σ w) := by
      filter_upwards [hD.continuousAt.eventually_ne hdisc, hVn] with w h_step_40688 hwV
      exact (hnum _ (aux_sym_5944 w hwV) h_step_40688).2 i
    have h3 := congrArg (fun L : E →L[ℂ] ℂ => L v) ((hL.congr_of_eventuallyEq heq.symm).unique hR)
    simp only [add_apply, smul_apply, Prod.mk_zero_zero,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply,
      aux_sym_6589, h_step_19508, map_zero, smul_eq_mul, mul_zero, add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  have hle : Module.finrank ℂ E ≤ d := by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) h_step_45030
  let e := ((c' : E →ₗ[ℂ] Fin d → ℂ).linearEquivOfInjective h_step_45030
    (by simp only [Module.finrank_fin_fun]; omega)).toContinuousLinearEquiv
  have he : (e : E →L[ℂ] Fin d → ℂ) = c' := ContinuousLinearMap.ext fun _ => rfl
  have h_step_54585 : ContDiffAt ℂ 1 c w₀ := h_step_8983.contDiffAt.comp w₀ h_step_3591
  have hcs : HasStrictFDerivAt c (e : E →L[ℂ] Fin d → ℂ) w₀ :=
    h_step_54585.hasStrictFDerivAt' (he ▸ hc') one_ne_zero
  obtain ⟨W, hW, h_step_29740⟩ := nhds_of_complex_lem_8 𝒢.eqn s₀ y₀ (hsep _ hdisc) (hF _ (aux_sym_5944 w₀ hw₀))
  set U := V ∩ (fun w => (c w, σ w)) ⁻¹' W
  have hU : U ∈ 𝓝 w₀ := inter_mem hVn (hgd.continuousAt.preimage_mem_nhds hW)
  have hN : c '' U ∈ 𝓝 s₀ := by
    rw [← hcs.map_nhds_eq_of_equiv]
    exact image_mem_map hU
  have hxd : ContinuousAt (fun x : ι → ℂ => eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326) (Φ w₀) :=
    ((complex_eval_of_mvpoly_lem (n := 1) 𝒢.aux_sym_8326).continuous.comp h_step_8983.continuous).continuousAt
  refine ⟨((fun x => (𝒢.aux_sym_313 x, eval x 𝒢.sep)) ⁻¹' W ∩ 𝒢.aux_sym_313 ⁻¹' (c '' U)) ∩
      {x | eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0},
    inter_mem (inter_mem
      ((h_step_8983.continuous.prodMk h_step_33682.continuous).continuousAt.preimage_mem_nhds hW)
      (h_step_8983.continuous.continuousAt.preimage_mem_nhds hN)) (hxd.eventually_ne hdisc), ?_⟩
  rintro x ⟨h_step_48475, ⟨hxW, h_step_14239⟩, hxd⟩
  obtain ⟨w, ⟨hwV, h_step_16462⟩, h_step_19795⟩ := h_step_14239
  have hpq := h_step_29740 _ hxW _ h_step_16462 h_step_19795.symm (hF x h_step_48475) (hF _ (aux_sym_5944 w hwV))
  have hs : eval x 𝒢.sep = eval (Φ w) 𝒢.sep := congrArg Prod.snd hpq
  have h_step_2965 : 𝒢.aux_sym_313 (Φ w) = 𝒢.aux_sym_313 x := h_step_19795
  refine ⟨w, hwV, funext fun i => ?_⟩
  have e1 := (hnum x h_step_48475 hxd).2 i
  have e2 := (hnum (Φ w) (aux_sym_5944 w hwV) (h_step_2965 ▸ hxd)).2 i
  rw [h_step_2965, ← hs, ← e1] at e2
  exact mul_left_cancel₀ hxd e2

end aux_sym_5167.aux_sym_6953
