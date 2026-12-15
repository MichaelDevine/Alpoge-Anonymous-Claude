import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticNs160
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

private theorem mvpoly_poly_eq_lem_1326 {X ι : Type} (S : Subalgebra ℂ (X → ℂ)) (f : ι → S)
    (P : MvPolynomial ι ℂ) (x : X) :
    (MvPolynomial.aeval f P : S).1 x = MvPolynomial.eval (fun i => (f i).1 x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private def complexAnalyticDef_32 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : Type}
    (D : Set E) (a : E → d → ℂ) (h0 : MatrixLinearNs996) : Subalgebra ℂ (D → ℂ) where
  carrier := {s | ∃ F : E → ℂ, AnalyticOnNhd ℂ F D ∧ ComplexAnalyticNs22 D a F ∧ ∀ w : D, s w = F w}
  mul_mem' := by
    rintro s t ⟨F, hF, polynomial_rings_le_lem_80, IsArtinGaloisLtPred82⟩ ⟨G, hG, aG, h_le_hyp_10430⟩
    exact ⟨fun w => F w * G w, hF.mul hG, ((h0 E d D a).2.2.1 F G polynomial_rings_le_lem_80 aG).2,
      fun w => by simp [IsArtinGaloisLtPred82, h_le_hyp_10430]⟩
  add_mem' := by
    rintro s t ⟨F, hF, polynomial_rings_le_lem_80, IsArtinGaloisLtPred82⟩ ⟨G, hG, aG, h_le_hyp_10430⟩
    exact ⟨fun w => F w + G w, hF.add hG, ((h0 E d D a).2.2.1 F G polynomial_rings_le_lem_80 aG).1,
      fun w => by simp [IsArtinGaloisLtPred82, h_le_hyp_10430]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => c, analyticOnNhd_const, ?_, fun w => rfl⟩
    simpa using (h0 E d D a).2.1 (MvPolynomial.C c)

private theorem complex_analytic_prop_lem_90 {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : Type} {D : Set E} (a : E → d → ℂ) (h0 : MatrixLinearNs996) (hD : IsOpen D)
    (hc : IsPreconnected D) : NoZeroDivisors (complexAnalyticDef_32 D a h0) := by
  refine ⟨fun {s t} hst => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨hs, ht⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨F, hF, -, IsArtinGaloisLtPred82⟩ := s.2
  obtain ⟨G, hG, -, h_le_hyp_10430⟩ := t.2
  obtain ⟨polynomial_rings_lt_lem_158, hw0⟩ : ∃ w : D, F w ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (Subtype.ext (funext fun w => by simp [IsArtinGaloisLtPred82, h]))
  have h_step_hyp_8710 : G =ᶠ[𝓝 (polynomial_rings_lt_lem_158 : E)] 0 := by
    filter_upwards [(hF polynomial_rings_lt_lem_158 polynomial_rings_lt_lem_158.2).continuousAt.eventually_ne hw0, hD.mem_nhds polynomial_rings_lt_lem_158.2] with w h1 h2
    have mvpoly_poly_tot_deg_le_lem_206 := congrFun (congrArg Subtype.val hst) ⟨w, h2⟩
    simp only [Subalgebra.coe_mul, Pi.mul_apply, IsArtinGaloisLtPred82, h_le_hyp_10430, ZeroMemClass.coe_zero, Pi.zero_apply,
      mul_eq_zero] at mvpoly_poly_tot_deg_le_lem_206
    exact mvpoly_poly_tot_deg_le_lem_206.resolve_left h1
  have h_ne_zero_hyp_1506 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc polynomial_rings_lt_lem_158.2 h_step_hyp_8710
  exact ht (Subtype.ext (funext fun w => by simpa [h_le_hyp_10430] using h_ne_zero_hyp_1506 w.2))

theorem complex_analytic_eq_lem_1002 : IsComplexAnalyticEqPred272 := by
  intro h0 E _ _ d κ D a ξ φ R hD hc ha hξ ⟨polynomial_rings_lt_lem_158, hw0, hR⟩ witt_subspace_prop_of_mvpoly_poly_lem_138
  classical
  have hdom := complex_analytic_prop_lem_90 a h0 hD hc
  let coords : d → complexAnalyticDef_32 D a h0 := fun i =>
    ⟨fun w => a w i, fun w => a w i, ha i,
      by simpa using (h0 E d D a).2.1 (MvPolynomial.X i), fun _ => rfl⟩
  let complex_analytic_eq_lem_98 : κ → complexAnalyticDef_32 D a h0 := fun k =>
    ⟨fun w => ξ w k, fun w => ξ w k, (hξ k).1, (hξ k).2, fun _ => rfl⟩
  let _ : Algebra (MvPolynomial d ℂ) (complexAnalyticDef_32 D a h0) :=
    (MvPolynomial.aeval coords).toRingHom.toAlgebra
  let point : D → complexAnalyticDef_32 D a h0 →+* ℂ := fun w =>
    (Pi.evalRingHom (fun _ : D => ℂ) w).comp (complexAnalyticDef_32 D a h0).val.toRingHom
  have h_step_hyp_18460 : ∀ w x, point w x = x.1 w := fun _ _ => rfl
  have h_step_hyp_10212 : ∀ w, (point w).comp (algebraMap (MvPolynomial d ℂ) _) =
      MvPolynomial.eval (a w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, h_step_hyp_18460, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact mvpoly_poly_eq_lem_1326 _ coords P w
  have h_ideal_mem_hyp_38 : ∀ w, (point w).comp (MvPolynomial.aeval complex_analytic_eq_lem_98).toRingHom =
      MvPolynomial.eval (ξ w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, h_step_hyp_18460, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact mvpoly_poly_eq_lem_1326 _ complex_analytic_eq_lem_98 P w
  have h_step_hyp_864 : ∀ (w : D) (p : Polynomial (MvPolynomial d ℂ)) (x : complexAnalyticDef_32 D a h0),
      (Polynomial.aeval x p).1 w = zmodDef_250 p (a w) (x.1 w) := by
    intro w p x
    rw [← h_step_hyp_18460, Polynomial.aeval_def, Polynomial.hom_eval₂, h_step_hyp_10212, zmodDef_250, Polynomial.eval_map,
      h_step_hyp_18460]
  have : Algebra.IsAlgebraic (MvPolynomial d ℂ) (complexAnalyticDef_32 D a h0) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨F, -, ⟨P, hP0, hP⟩, IsArtinGaloisLtPred82⟩ := x.2
    refine ⟨P, hP0, Subtype.ext (funext fun w => ?_)⟩
    rw [h_step_hyp_864, IsArtinGaloisLtPred82]
    exact hP w w.2
  set f := R.map (MvPolynomial.aeval complex_analytic_eq_lem_98).toRingHom with hf
  have h_step_hyp_23872 : ∀ w, f.map (point w) = R.map (MvPolynomial.eval (ξ w)) := fun w => by
    rw [hf, Polynomial.map_map, h_ideal_mem_hyp_38]
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    intro h
    apply hR
    rw [← h_step_hyp_23872 ⟨polynomial_rings_lt_lem_158, hw0⟩, h, Polynomial.map_zero]
  obtain ⟨g, hg0, q, hq⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := MvPolynomial d ℂ) core_arithmetic_eq_zero_lem_46
  refine ⟨g, hg0, fun w hw => ?_⟩
  have mvpoly_poly_coeff_eq_lem_106 := congrArg (fun p => (p.map (point ⟨w, hw⟩)).eval (φ w)) hq
  simp only [Polynomial.map_map, h_step_hyp_10212, Polynomial.map_mul, Polynomial.eval_mul, h_step_hyp_23872] at mvpoly_poly_coeff_eq_lem_106
  rw [zmodDef_250, mvpoly_poly_coeff_eq_lem_106]
  have := witt_subspace_prop_of_mvpoly_poly_lem_138 w hw
  rw [zmodDef_250] at this
  rw [this, zero_mul]

end MatrixLinearNs2372.MatrixLinearNs1428
