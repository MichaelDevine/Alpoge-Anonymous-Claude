import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticNs160

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

private theorem mvpoly_poly_eq_lem_1012 {d : Type} (Q : MvPolynomial (Option d) ℂ) (w : d → ℂ) (y : ℂ) :
    zmodDef_250 (MvPolynomial.optionEquivLeft ℂ d Q) w y = MvPolynomial.eval (fun o => o.elim y w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [zmodDef_250, MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [zmodDef_250, map_add, Polynomial.map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [zmodDef_250, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at *
    rw [hp]
    cases i <;> simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]

private theorem has_deriv_eq_of_mvpoly_poly_lem_4 {σ : Type} [Fintype σ] (p : MvPolynomial σ ℂ) {v : ℂ → σ → ℂ}
    {v' : σ → ℂ} {t₀ : ℂ} (core_arithmetic_eq_lem_15176 : ∀ j, HasDerivAt (fun t => v t j) (v' j) t₀) :
    HasDerivAt (fun t => MvPolynomial.eval (v t) p)
      (∑ j, v' j * MvPolynomial.eval (v t₀) (MvPolynomial.pderiv j p)) t₀ := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t₀ a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    convert hp.mul (core_arithmetic_eq_lem_15176 i) using 1
    · ext t; simp
    · simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, mul_add,
        Finset.sum_add_distrib, Finset.sum_mul, MvPolynomial.eval_X]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        ring
      · simp [Pi.single_apply, mul_comm]

private theorem poly_has_deriv_eq_of_mvpoly_lem {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) :
    HasDerivAt (fun y => zmodDef_250 P w y) (zmodDef_250 (Polynomial.derivative P) w y) y := by
  simpa [zmodDef_250, Polynomial.derivative_map] using (P.map (MvPolynomial.eval w)).hasDerivAt y

private theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_22 {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (h : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (hP : zmodDef_250 P w y = 0) : zmodDef_250 R w y = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : zmodDef_250 (R ^ n) w y = 0 := by
    simp only [hc, zmodDef_250, Polynomial.map_mul, Polynomial.eval_mul]
    exact mul_eq_zero_of_left hP _
  have h2 : zmodDef_250 (R ^ n) w y = zmodDef_250 R w y ^ n := by simp [zmodDef_250, Polynomial.map_pow, Polynomial.eval_pow]
  exact (pow_eq_zero_iff hn.ne').mp (h2 ▸ h1)

private theorem mvpoly_poly_deriv_eq_lem_228 {d : Type} {P u v : Polynomial (MvPolynomial d ℂ)} {h : MvPolynomial d ℂ}
    (huv : u * P + v * Polynomial.derivative P = Polynomial.C h) {w : d → ℂ} {y : ℂ} (hP : zmodDef_250 P w y = 0) :
    zmodDef_250 v w y * zmodDef_250 (Polynomial.derivative P) w y = MvPolynomial.eval w h := by
  have := congrArg (fun R => zmodDef_250 R w y) huv
  simp only [zmodDef_250, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.map_C, Polynomial.eval_C] at this hP
  simp only [hP, mul_zero, zero_add] at this
  exact this

private theorem deriv_eq_zero_of_mvpoly_poly_lem_12 {d : Type} [Fintype d] (Q : MvPolynomial (Option d) ℂ) (w : d → ℂ) (y : ℂ) :
    MvPolynomial.eval (fun o => o.elim y w) (MvPolynomial.pderiv none Q) =
      zmodDef_250 (Polynomial.derivative (MvPolynomial.optionEquivLeft ℂ d Q)) w y := by
  classical
  have h1 := has_deriv_eq_of_mvpoly_poly_lem_4 Q (v := fun t o => o.elim (y + t) w) (v' := fun o => o.elim 1 0)
    (t₀ := 0) fun o => by
      cases o
      · simpa using (hasDerivAt_id (0 : ℂ)).const_add y
      · simpa using hasDerivAt_const (0 : ℂ) _
  have h2 : HasDerivAt (fun t => zmodDef_250 (MvPolynomial.optionEquivLeft ℂ d Q) w (y + t))
      (zmodDef_250 (Polynomial.derivative (MvPolynomial.optionEquivLeft ℂ d Q)) w y) 0 :=
    HasDerivAt.comp_const_add y 0 (by simpa using poly_has_deriv_eq_of_mvpoly_lem _ w y)
  simp only [mvpoly_poly_eq_lem_1012] at h2
  have := h1.unique h2
  simpa [Fintype.sum_option] using this

private theorem deriv_eq_of_analytic_lem (n0 : MatrixLinearNs996) (val_fld_6506 : MvpolyPolyStruct14) {d : Type} [Fintype d] {D : Set (d → ℂ)}
    {φ : (d → ℂ) → ℂ} (z : d → ℂ) (hD : IsOpen D) (hφ : AnalyticOnNhd ℂ φ D) (hN : IsMatrixLinearEqPred582 D φ) :
    IsMatrixLinearEqPred582 D fun w => fderiv ℂ φ w z := by
  classical
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨Q, hQ⟩ := val_fld_6506 d Unit (fun _ => P) fun _ => hP0
  obtain ⟨n, hn, hdvd⟩ := hQ ()
  obtain ⟨u, v, huv⟩ := Q.sep ()
  have hR : ∀ w ∈ D, zmodDef_250 (Q.P ()) w (φ w) = 0 := fun w hw => complex_analytic_eq_zero_of_mvpoly_poly_lem_22 hn hdvd (hP w hw)
  set ArtinGaloisNs2632 := (MvPolynomial.optionEquivLeft ℂ d).symm (Q.P ())
  have h_eq_hyp_2992 : MvPolynomial.optionEquivLeft ℂ d ArtinGaloisNs2632 = Q.P () := AlgEquiv.apply_symm_apply _ _
  set S : MvPolynomial (Option d) ℂ := -((MvPolynomial.optionEquivLeft ℂ d).symm v *
    ∑ i, MvPolynomial.C (z i) * MvPolynomial.pderiv (some i) ArtinGaloisNs2632)
  have key : ∀ w ∈ D, MvPolynomial.eval w Q.h * fderiv ℂ φ w z =
      MvPolynomial.eval (fun o => o.elim (φ w) w) S := by
    intro w hw
    have h_step_hyp_45128 : HasDerivAt (fun t : ℂ => w + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add w
    have hf : HasDerivAt (fun t : ℂ => φ (w + t • z)) (fderiv ℂ φ w z) 0 :=
      (hφ w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_step_hyp_45128 (by simp)
    have h_step_hyp_46074 : ∀ o : Option d, HasDerivAt (fun t : ℂ => o.elim (φ (w + t • z)) (w + t • z))
        (o.elim (fderiv ℂ φ w z) z) 0 := by
      intro o
      cases o with
      | none => exact hf
      | some i => simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (z i)).const_add (w i)
    have hD' : ∀ᶠ t in 𝓝 (0 : ℂ), w + t • z ∈ D :=
      h_step_hyp_45128.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hw)
    have h0 : HasDerivAt (fun t : ℂ =>
        MvPolynomial.eval (fun o => o.elim (φ (w + t • z)) (w + t • z)) ArtinGaloisNs2632) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (hD'.mono fun t ht => by
        simp only
        rw [← mvpoly_poly_eq_lem_1012, h_eq_hyp_2992]
        exact hR _ ht)
    have diff_deriv_eq_lem_12 := (has_deriv_eq_of_mvpoly_poly_lem_4 ArtinGaloisNs2632 h_step_hyp_46074).unique h0
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_smul, add_zero] at diff_deriv_eq_lem_12
    rw [deriv_eq_zero_of_mvpoly_poly_lem_12, h_eq_hyp_2992] at diff_deriv_eq_lem_12
    rw [← mvpoly_poly_deriv_eq_lem_228 huv (hR w hw)]
    have core_arithmetic_eq_lem_15176 : MvPolynomial.eval (fun o => o.elim (φ w) w) ((MvPolynomial.optionEquivLeft ℂ d).symm v) =
        zmodDef_250 v w (φ w) := by
      rw [← mvpoly_poly_eq_lem_1012, AlgEquiv.apply_symm_apply]
    simp only [S, map_neg, map_mul, map_sum, MvPolynomial.eval_C, core_arithmetic_eq_lem_15176]
    linear_combination zmodDef_250 v w (φ w) * diff_deriv_eq_lem_12
  have hχ : ∀ o : Option d, ComplexAnalyticNs22 D id fun w => o.elim (φ w) w := by
    intro o
    cases o with
    | none => exact ⟨P, hP0, hP⟩
    | some i => simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)
  obtain ⟨T, val_fld_2864, hT⟩ := (n0 (d → ℂ) d D id).1 (Option d) (fun w o => o.elim (φ w) w) S hχ
  refine (n0 (d → ℂ) d D id).2.2.2.2.1 _ Q.h Q.ne ⟨T, val_fld_2864, fun w hw => ?_⟩
  show zmodDef_250 T w (MvPolynomial.eval w Q.h * fderiv ℂ φ w z) = 0
  rw [key w hw]
  exact hT w hw

private theorem deriv_eq_zero_of_analytic_lem (val_fld_6506 : MvpolyPolyStruct14) {d1 d2 : Type} [Fintype d1] [Fintype d2]
    {D : Set (d1 ⊕ d2 → ℂ)} {φ : (d1 ⊕ d2 → ℂ) → ℂ} (hD : IsOpen D) (hφ : AnalyticOnNhd ℂ φ D)
    (hA : ComplexAnalyticNs22 D (fun w i => w (.inl i)) φ) (z : d1 ⊕ d2 → ℂ) (hz : ∀ i, z (.inl i) = 0) :
    ∀ w ∈ D, fderiv ℂ φ w z = 0 := by
  classical
  obtain ⟨P, hP0, hP⟩ := hA
  obtain ⟨Q, hQ⟩ := val_fld_6506 d1 Unit (fun _ => P) fun _ => hP0
  obtain ⟨n, hn, hdvd⟩ := hQ ()
  obtain ⟨u, v, huv⟩ := Q.sep ()
  have hR : ∀ w ∈ D, zmodDef_250 (Q.P ()) (fun i => w (.inl i)) (φ w) = 0 := fun w hw =>
    complex_analytic_eq_zero_of_mvpoly_poly_lem_22 hn hdvd (hP w hw)
  have witt_subspace_eq_zero_lem_174 : ∀ w ∈ D, MvPolynomial.eval (fun i => w (.inl i)) Q.h * fderiv ℂ φ w z = 0 := by
    intro w hw
    have h_step_hyp_45128 : HasDerivAt (fun t : ℂ => w + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add w
    have hf : HasDerivAt (fun t : ℂ => φ (w + t • z)) (fderiv ℂ φ w z) 0 :=
      (hφ w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_step_hyp_45128 (by simp)
    have hg := (poly_has_deriv_eq_of_mvpoly_lem (Q.P ()) (fun i => w (.inl i)) (φ w)).comp_of_eq 0 hf (by simp)
    have hD' : ∀ᶠ t in 𝓝 (0 : ℂ), w + t • z ∈ D :=
      h_step_hyp_45128.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hw)
    have h0 := hg.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (hD'.mono fun t ht => by
      have hw' : (fun i => (w + t • z) (.inl i)) = fun i => w (.inl i) := by
        ext i
        simp [hz]
      have := hR _ ht
      rw [hw'] at this
      exact this))
    rw [← mvpoly_poly_deriv_eq_lem_228 huv (hR w hw), mul_assoc, h0, mul_zero]
  intro w hw
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x Q.h ≠ 0 := by
    by_contra! H
    exact Q.ne (MvPolynomial.funext fun x => by simp [H x])
  set c : d1 ⊕ d2 → ℂ := Sum.elim (x - fun i => w (.inl i)) 0
  set g : ℂ → ℂ := fun t => MvPolynomial.eval (fun i => (w + t • c) (.inl i)) Q.h
  have hg1 : g 1 ≠ 0 := by simpa [g, c] using hx
  have hgd : Differentiable ℂ g := fun t =>
    (has_deriv_eq_of_mvpoly_poly_lem_4 Q.h (v' := fun i => c (.inl i)) (t₀ := t) fun i => by
      simpa using ((hasDerivAt_id t).mul_const (c (.inl i))).const_add (w (.inl i))).differentiableAt
  rcases (hgd.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have hgu : AnalyticOnNhd ℂ g Set.univ := fun t _ => hgd.analyticAt t
    exact absurd (hgu.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) h (Set.mem_univ 1)) hg1
  · have hlc : Continuous fun t : ℂ => w + t • c := by fun_prop
    have hD' : ∀ᶠ t in 𝓝 (0 : ℂ), w + t • c ∈ D :=
      hlc.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hw)
    have hψ : ContinuousAt (fun w' => fderiv ℂ φ w' z) w :=
      (hφ.fderiv w hw).continuousAt.clm_apply continuousAt_const
    have hc0 : ContinuousAt (fun t : ℂ => fderiv ℂ φ (w + t • c) z) 0 :=
      hψ.comp_of_eq hlc.continuousAt (by simp)
    have ht := hc0.tendsto
    simp only [zero_smul, add_zero] at ht
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), fderiv ℂ φ (w + t • c) z = 0 := by
      filter_upwards [h, nhdsWithin_le_nhds hD'] with t hgt h_le_hyp_3840
      exact (mul_eq_zero.mp (witt_subspace_eq_zero_lem_174 _ h_le_hyp_3840)).resolve_left hgt
    exact tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds ht)
      (tendsto_const_nhds.congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun t ht => ht.symm))

theorem complex_analytic_eq_lem_454 : IsComplexAnalyticEqPred170 := by
  intro n0 val_fld_6506
  refine ⟨fun d _ D φ z hD hφ hN => deriv_eq_of_analytic_lem n0 val_fld_6506 z hD hφ hN, ?_⟩
  intro d1 d2 _ _ D φ hD hφ hA w hw z hz
  exact deriv_eq_zero_of_analytic_lem val_fld_6506 hD hφ hA z hz w hw

end MatrixLinearNs2372.MatrixLinearNs1428
