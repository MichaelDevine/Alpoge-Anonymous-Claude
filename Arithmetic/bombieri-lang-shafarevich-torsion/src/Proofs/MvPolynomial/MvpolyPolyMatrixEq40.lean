import Mathlib
import Proofs.Convex.ConvexMvpolyPoly5
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

private theorem mvpoly_aeval_eq_of_subalgebra_lem_2 {X ι : Type} (S : Subalgebra ℂ (X → ℂ)) (f : ι → S)
    (P : MvPolynomial ι ℂ) (x : X) :
    (MvPolynomial.aeval f P : S).1 x = MvPolynomial.eval (fun i => (f i).1 x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private def mvpolySubalgebraComplexDef_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d : Type}
    (D : Set E) (a : E → d → ℂ) (h0 : aux_sym_3759) : Subalgebra ℂ (D → ℂ) where
  carrier := {s | ∃ F : E → ℂ, AnalyticOnNhd ℂ F D ∧ AuxNs1017 D a F ∧ ∀ w : D, s w = F w}
  mul_mem' := by
    rintro s t ⟨F, hF, aux_sym_624, aux_sym_8653⟩ ⟨G, hG, aG, h_step_37178⟩
    exact ⟨fun w => F w * G w, hF.mul hG, ((h0 E d D a).2.2.1 F G aux_sym_624 aG).2,
      fun w => by simp [aux_sym_8653, h_step_37178]⟩
  add_mem' := by
    rintro s t ⟨F, hF, aux_sym_624, aux_sym_8653⟩ ⟨G, hG, aG, h_step_37178⟩
    exact ⟨fun w => F w + G w, hF.add hG, ((h0 E d D a).2.2.1 F G aux_sym_624 aG).1,
      fun w => by simp [aux_sym_8653, h_step_37178]⟩
  algebraMap_mem' := by
    intro c
    refine ⟨fun _ => c, analyticOnNhd_const, ?_, fun w => rfl⟩
    simpa using (h0 E d D a).2.1 (MvPolynomial.C c)

private theorem of_complex_norm_lem_28 {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {d : Type} {D : Set E} (a : E → d → ℂ) (h0 : aux_sym_3759) (hD : IsOpen D)
    (hc : IsPreconnected D) : NoZeroDivisors (mvpolySubalgebraComplexDef_2 D a h0) := by
  refine ⟨fun {s t} hst => ?_⟩
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  obtain ⟨hs, ht⟩ := aux_sym_8036
  obtain ⟨F, hF, -, aux_sym_8653⟩ := s.2
  obtain ⟨G, hG, -, h_step_37178⟩ := t.2
  obtain ⟨aux_sym_6643, hw0⟩ : ∃ w : D, F w ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (Subtype.ext (funext fun w => by simp [aux_sym_8653, h]))
  have h_step_7652 : G =ᶠ[𝓝 (aux_sym_6643 : E)] 0 := by
    filter_upwards [(hF aux_sym_6643 aux_sym_6643.2).continuousAt.eventually_ne hw0, hD.mem_nhds aux_sym_6643.2] with w h1 h2
    have aux_sym_8200 := congrFun (congrArg Subtype.val hst) ⟨w, h2⟩
    simp only [Subalgebra.coe_mul, Pi.mul_apply, aux_sym_8653, h_step_37178, ZeroMemClass.coe_zero, Pi.zero_apply,
      mul_eq_zero] at aux_sym_8200
    exact aux_sym_8200.resolve_left h1
  have h_step_41509 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc aux_sym_6643.2 h_step_7652
  exact ht (Subtype.ext (funext fun w => by simpa [h_step_37178] using h_step_41509 w.2))

theorem aux_lem_32061 : auxDef_11126 := by
  intro h0 E _ _ d κ D a ξ φ R hD hc ha hξ ⟨aux_sym_6643, hw0, hR⟩ aux_sym_5102
  classical
  have hdom := of_complex_norm_lem_28 a h0 hD hc
  let coords : d → mvpolySubalgebraComplexDef_2 D a h0 := fun i =>
    ⟨fun w => a w i, fun w => a w i, ha i,
      by simpa using (h0 E d D a).2.1 (MvPolynomial.X i), fun _ => rfl⟩
  let aux_sym_1281 : κ → mvpolySubalgebraComplexDef_2 D a h0 := fun k =>
    ⟨fun w => ξ w k, fun w => ξ w k, (hξ k).1, (hξ k).2, fun _ => rfl⟩
  let _ : Algebra (MvPolynomial d ℂ) (mvpolySubalgebraComplexDef_2 D a h0) :=
    (MvPolynomial.aeval coords).toRingHom.toAlgebra
  let point : D → mvpolySubalgebraComplexDef_2 D a h0 →+* ℂ := fun w =>
    (Pi.evalRingHom (fun _ : D => ℂ) w).comp (mvpolySubalgebraComplexDef_2 D a h0).val.toRingHom
  have h_step_16316 : ∀ w x, point w x = x.1 w := fun _ _ => rfl
  have h_step_8983 : ∀ w, (point w).comp (algebraMap (MvPolynomial d ℂ) _) =
      MvPolynomial.eval (a w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, h_step_16316, RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact mvpoly_aeval_eq_of_subalgebra_lem_2 _ coords P w
  have h_step_27057 : ∀ w, (point w).comp (MvPolynomial.aeval aux_sym_1281).toRingHom =
      MvPolynomial.eval (ξ w) := fun w => RingHom.ext fun P => by
    simp only [RingHom.coe_comp, Function.comp_apply, h_step_16316, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact mvpoly_aeval_eq_of_subalgebra_lem_2 _ aux_sym_1281 P w
  have h_step_709 : ∀ (w : D) (p : Polynomial (MvPolynomial d ℂ)) (x : mvpolySubalgebraComplexDef_2 D a h0),
      (Polynomial.aeval x p).1 w = aux_sym_7206 p (a w) (x.1 w) := by
    intro w p x
    rw [← h_step_16316, Polynomial.aeval_def, Polynomial.hom_eval₂, h_step_8983, aux_sym_7206, Polynomial.eval_map,
      h_step_16316]
  have : Algebra.IsAlgebraic (MvPolynomial d ℂ) (mvpolySubalgebraComplexDef_2 D a h0) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨F, -, ⟨P, hP0, hP⟩, aux_sym_8653⟩ := x.2
    refine ⟨P, hP0, Subtype.ext (funext fun w => ?_)⟩
    rw [h_step_709, aux_sym_8653]
    exact hP w w.2
  set f := R.map (MvPolynomial.aeval aux_sym_1281).toRingHom with hf
  have h_step_21156 : ∀ w, f.map (point w) = R.map (MvPolynomial.eval (ξ w)) := fun w => by
    rw [hf, Polynomial.map_map, h_step_27057]
  have aux_sym_706 : f ≠ 0 := by
    intro h
    apply hR
    rw [← h_step_21156 ⟨aux_sym_6643, hw0⟩, h, Polynomial.map_zero]
  obtain ⟨g, hg0, q, hq⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := MvPolynomial d ℂ) aux_sym_706
  refine ⟨g, hg0, fun w hw => ?_⟩
  have aux_sym_5060 := congrArg (fun p => (p.map (point ⟨w, hw⟩)).eval (φ w)) hq
  simp only [Polynomial.map_map, h_step_8983, Polynomial.map_mul, Polynomial.eval_mul, h_step_21156] at aux_sym_5060
  rw [aux_sym_7206, aux_sym_5060]
  have := aux_sym_5102 w hw
  rw [aux_sym_7206] at this
  rw [this, zero_mul]

end aux_sym_9078.aux_sym_5475
