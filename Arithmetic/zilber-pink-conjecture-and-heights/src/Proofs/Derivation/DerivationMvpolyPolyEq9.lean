import Mathlib
import Proofs.Convex.ConvexMvpolyPoly5

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

private theorem mvpoly_complex_eq_of_option_lem {d : Type} (Q : MvPolynomial (Option d) ℂ) (w : d → ℂ) (y : ℂ) :
    aux_sym_7206 (MvPolynomial.optionEquivLeft ℂ d Q) w y = MvPolynomial.eval (fun o => o.elim y w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [aux_sym_7206, MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [aux_sym_7206, map_add, Polynomial.map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [aux_sym_7206, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at *
    rw [hp]
    cases i <;> simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]

private theorem deriv_eval_of_mvpoly_lem_2 {σ : Type} [Fintype σ] (p : MvPolynomial σ ℂ) {v : ℂ → σ → ℂ}
    {v' : σ → ℂ} {t₀ : ℂ} (aux_sym_6589 : ∀ j, HasDerivAt (fun t => v t j) (v' j) t₀) :
    HasDerivAt (fun t => MvPolynomial.eval (v t) p)
      (∑ j, v' j * MvPolynomial.eval (v t₀) (MvPolynomial.pderiv j p)) t₀ := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t₀ a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    convert hp.mul (aux_sym_6589 i) using 1
    · ext t; simp
    · simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, mul_add,
        Finset.sum_add_distrib, Finset.sum_mul, MvPolynomial.eval_X]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        ring
      · simp [Pi.single_apply, mul_comm]

private theorem poly_deriv_of_mvpoly_lem {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) :
    HasDerivAt (fun y => aux_sym_7206 P w y) (aux_sym_7206 (Polynomial.derivative P) w y) y := by
  simpa [aux_sym_7206, Polynomial.derivative_map] using (P.map (MvPolynomial.eval w)).hasDerivAt y

private theorem eq_zero_of_mvpoly_poly_lem_15 {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (h : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (hP : aux_sym_7206 P w y = 0) : aux_sym_7206 R w y = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : aux_sym_7206 (R ^ n) w y = 0 := by
    simp only [hc, aux_sym_7206, Polynomial.map_mul, Polynomial.eval_mul]
    exact mul_eq_zero_of_left hP _
  have h2 : aux_sym_7206 (R ^ n) w y = aux_sym_7206 R w y ^ n := by simp [aux_sym_7206, Polynomial.map_pow, Polynomial.eval_pow]
  exact (pow_eq_zero_iff hn.ne').mp (h2 ▸ h1)

private theorem mvpoly_poly_eq_of_complex_lem_12 {d : Type} {P u v : Polynomial (MvPolynomial d ℂ)} {h : MvPolynomial d ℂ}
    (huv : u * P + v * Polynomial.derivative P = Polynomial.C h) {w : d → ℂ} {y : ℂ} (hP : aux_sym_7206 P w y = 0) :
    aux_sym_7206 v w y * aux_sym_7206 (Polynomial.derivative P) w y = MvPolynomial.eval w h := by
  have := congrArg (fun R => aux_sym_7206 R w y) huv
  simp only [aux_sym_7206, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.map_C, Polynomial.eval_C] at this hP
  simp only [hP, mul_zero, zero_add] at this
  exact this

private theorem mvpoly_of_option_lem {d : Type} [Fintype d] (Q : MvPolynomial (Option d) ℂ) (w : d → ℂ) (y : ℂ) :
    MvPolynomial.eval (fun o => o.elim y w) (MvPolynomial.pderiv none Q) =
      aux_sym_7206 (Polynomial.derivative (MvPolynomial.optionEquivLeft ℂ d Q)) w y := by
  classical
  have h1 := deriv_eval_of_mvpoly_lem_2 Q (v := fun t o => o.elim (y + t) w) (v' := fun o => o.elim 1 0)
    (t₀ := 0) fun o => by
      cases o
      · simpa using (hasDerivAt_id (0 : ℂ)).const_add y
      · simpa using hasDerivAt_const (0 : ℂ) _
  have h2 : HasDerivAt (fun t => aux_sym_7206 (MvPolynomial.optionEquivLeft ℂ d Q) w (y + t))
      (aux_sym_7206 (Polynomial.derivative (MvPolynomial.optionEquivLeft ℂ d Q)) w y) 0 :=
    HasDerivAt.comp_const_add y 0 (by simpa using poly_deriv_of_mvpoly_lem _ w y)
  simp only [mvpoly_complex_eq_of_option_lem] at h2
  have := h1.unique h2
  simpa [Fintype.sum_option] using this

private theorem complex_deriv_lem_103 (n0 : aux_sym_3759) (aux_sym_10609 : mvpolyPolyComplexDef_3) {d : Type} [Fintype d] {D : Set (d → ℂ)}
    {φ : (d → ℂ) → ℂ} (z : d → ℂ) (hD : IsOpen D) (hφ : AnalyticOnNhd ℂ φ D) (hN : complexDef_202 D φ) :
    complexDef_202 D fun w => fderiv ℂ φ w z := by
  classical
  obtain ⟨P, hP0, hP⟩ := hN
  obtain ⟨Q, hQ⟩ := aux_sym_10609 d Unit (fun _ => P) fun _ => hP0
  obtain ⟨n, hn, hdvd⟩ := hQ ()
  obtain ⟨u, v, huv⟩ := Q.sep ()
  have hR : ∀ w ∈ D, aux_sym_7206 (Q.P ()) w (φ w) = 0 := fun w hw => eq_zero_of_mvpoly_poly_lem_15 hn hdvd (hP w hw)
  set aux_sym_9152 := (MvPolynomial.optionEquivLeft ℂ d).symm (Q.P ())
  have h_step_17170 : MvPolynomial.optionEquivLeft ℂ d aux_sym_9152 = Q.P () := AlgEquiv.apply_symm_apply _ _
  set S : MvPolynomial (Option d) ℂ := -((MvPolynomial.optionEquivLeft ℂ d).symm v *
    ∑ i, MvPolynomial.C (z i) * MvPolynomial.pderiv (some i) aux_sym_9152)
  have key : ∀ w ∈ D, MvPolynomial.eval w Q.h * fderiv ℂ φ w z =
      MvPolynomial.eval (fun o => o.elim (φ w) w) S := by
    intro w hw
    have h_step_39849 : HasDerivAt (fun t : ℂ => w + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add w
    have hf : HasDerivAt (fun t : ℂ => φ (w + t • z)) (fderiv ℂ φ w z) 0 :=
      (hφ w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_step_39849 (by simp)
    have h_step_40667 : ∀ o : Option d, HasDerivAt (fun t : ℂ => o.elim (φ (w + t • z)) (w + t • z))
        (o.elim (fderiv ℂ φ w z) z) 0 := by
      intro o
      cases o with
      | none => exact hf
      | some i => simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (z i)).const_add (w i)
    have hD' : ∀ᶠ t in 𝓝 (0 : ℂ), w + t • z ∈ D :=
      h_step_39849.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hw)
    have h0 : HasDerivAt (fun t : ℂ =>
        MvPolynomial.eval (fun o => o.elim (φ (w + t • z)) (w + t • z)) aux_sym_9152) 0 0 :=
      (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (hD'.mono fun t ht => by
        simp only
        rw [← mvpoly_complex_eq_of_option_lem, h_step_17170]
        exact hR _ ht)
    have aux_sym_2511 := (deriv_eval_of_mvpoly_lem_2 aux_sym_9152 h_step_40667).unique h0
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_smul, add_zero] at aux_sym_2511
    rw [mvpoly_of_option_lem, h_step_17170] at aux_sym_2511
    rw [← mvpoly_poly_eq_of_complex_lem_12 huv (hR w hw)]
    have aux_sym_6589 : MvPolynomial.eval (fun o => o.elim (φ w) w) ((MvPolynomial.optionEquivLeft ℂ d).symm v) =
        aux_sym_7206 v w (φ w) := by
      rw [← mvpoly_complex_eq_of_option_lem, AlgEquiv.apply_symm_apply]
    simp only [S, map_neg, map_mul, map_sum, MvPolynomial.eval_C, aux_sym_6589]
    linear_combination aux_sym_7206 v w (φ w) * aux_sym_2511
  have hχ : ∀ o : Option d, AuxNs1017 D id fun w => o.elim (φ w) w := by
    intro o
    cases o with
    | none => exact ⟨P, hP0, hP⟩
    | some i => simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)
  obtain ⟨T, aux_sym_4786, hT⟩ := (n0 (d → ℂ) d D id).1 (Option d) (fun w o => o.elim (φ w) w) S hχ
  refine (n0 (d → ℂ) d D id).2.2.2.2.1 _ Q.h Q.ne ⟨T, aux_sym_4786, fun w hw => ?_⟩
  show aux_sym_7206 T w (MvPolynomial.eval w Q.h * fderiv ℂ φ w z) = 0
  rw [key w hw]
  exact hT w hw

private theorem complex_deriv_eq_zero_lem (aux_sym_10609 : mvpolyPolyComplexDef_3) {d1 d2 : Type} [Fintype d1] [Fintype d2]
    {D : Set (d1 ⊕ d2 → ℂ)} {φ : (d1 ⊕ d2 → ℂ) → ℂ} (hD : IsOpen D) (hφ : AnalyticOnNhd ℂ φ D)
    (hA : AuxNs1017 D (fun w i => w (.inl i)) φ) (z : d1 ⊕ d2 → ℂ) (hz : ∀ i, z (.inl i) = 0) :
    ∀ w ∈ D, fderiv ℂ φ w z = 0 := by
  classical
  obtain ⟨P, hP0, hP⟩ := hA
  obtain ⟨Q, hQ⟩ := aux_sym_10609 d1 Unit (fun _ => P) fun _ => hP0
  obtain ⟨n, hn, hdvd⟩ := hQ ()
  obtain ⟨u, v, huv⟩ := Q.sep ()
  have hR : ∀ w ∈ D, aux_sym_7206 (Q.P ()) (fun i => w (.inl i)) (φ w) = 0 := fun w hw =>
    eq_zero_of_mvpoly_poly_lem_15 hn hdvd (hP w hw)
  have aux_sym_6647 : ∀ w ∈ D, MvPolynomial.eval (fun i => w (.inl i)) Q.h * fderiv ℂ φ w z = 0 := by
    intro w hw
    have h_step_39849 : HasDerivAt (fun t : ℂ => w + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add w
    have hf : HasDerivAt (fun t : ℂ => φ (w + t • z)) (fderiv ℂ φ w z) 0 :=
      (hφ w hw).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h_step_39849 (by simp)
    have hg := (poly_deriv_of_mvpoly_lem (Q.P ()) (fun i => w (.inl i)) (φ w)).comp_of_eq 0 hf (by simp)
    have hD' : ∀ᶠ t in 𝓝 (0 : ℂ), w + t • z ∈ D :=
      h_step_39849.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hw)
    have h0 := hg.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (hD'.mono fun t ht => by
      have hw' : (fun i => (w + t • z) (.inl i)) = fun i => w (.inl i) := by
        ext i
        simp [hz]
      have := hR _ ht
      rw [hw'] at this
      exact this))
    rw [← mvpoly_poly_eq_of_complex_lem_12 huv (hR w hw), mul_assoc, h0, mul_zero]
  intro w hw
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x Q.h ≠ 0 := by
    by_contra! H
    exact Q.ne (MvPolynomial.funext fun x => by simp [H x])
  set c : d1 ⊕ d2 → ℂ := Sum.elim (x - fun i => w (.inl i)) 0
  set g : ℂ → ℂ := fun t => MvPolynomial.eval (fun i => (w + t • c) (.inl i)) Q.h
  have hg1 : g 1 ≠ 0 := by simpa [g, c] using hx
  have hgd : Differentiable ℂ g := fun t =>
    (deriv_eval_of_mvpoly_lem_2 Q.h (v' := fun i => c (.inl i)) (t₀ := t) fun i => by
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
    have aux_sym_398 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), fderiv ℂ φ (w + t • c) z = 0 := by
      filter_upwards [h, nhdsWithin_le_nhds hD'] with t hgt h_step_13995
      exact (mul_eq_zero.mp (aux_sym_6647 _ h_step_13995)).resolve_left hgt
    exact tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds ht)
      (tendsto_const_nhds.congr' (aux_sym_398.mono fun t ht => ht.symm))

theorem aux_lem_14707 : auxDef_7376 := by
  intro n0 aux_sym_10609
  refine ⟨fun d _ D φ z hD hφ hN => complex_deriv_lem_103 n0 aux_sym_10609 z hD hφ hN, ?_⟩
  intro d1 d2 _ _ D φ hD hφ hA w hw z hz
  exact complex_deriv_eq_zero_lem aux_sym_10609 hD hφ hA z hz w hw

end aux_sym_9078.aux_sym_5475
