import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.MatrixLinearNs1428

private lemma matrix_sum_eq_lem_128 {n : Type} [Fintype n] [DecidableEq n]
    (f : Module.Dual ℂ (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    f M = ∑ p, ∑ q, f (Matrix.single p q 1) * M p q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show Matrix.single p q (M p q) = M p q • Matrix.single p q (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma complex_analytic_mem_of_submodule_matrix_lem {n : Type} [Fintype n] (S : Submodule ℂ (Matrix n n ℂ))
    (M : Matrix n n ℂ) (h : ∀ f : Module.Dual ℂ (Matrix n n ℂ), (∀ x ∈ S, f x = 0) → f M = 0) :
    M ∈ S := by
  by_contra hM
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hM inferInstance
  refine hf (h f fun x hx => ?_)
  have hx' : f x ∈ S.map f := Submodule.mem_map_of_mem hx
  rwa [hS, Submodule.mem_bot] at hx'

private lemma analytic_eq_of_matrix_lem_2 {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (F : (d → ℂ) → Matrix n n ℂ) (s : Set (d → ℂ)) (hF : IsAnalyticMatrixMatrixEqPred ℂ F s)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : AnalyticOnNhd ℂ (fun w => f (F w)) s := by
  have e : (fun w => f (F w)) = fun w => ∑ p, ∑ q, f (Matrix.single p q 1) * F w p q :=
    funext fun w => matrix_sum_eq_lem_128 f (F w)
  rw [e]
  exact Finset.analyticOnNhd_fun_sum _ fun p _ => Finset.analyticOnNhd_fun_sum _ fun q _ =>
    analyticOnNhd_const.mul (hF p q)

private lemma complex_analytic_eq_of_matrix_lem_2 {d n : Type} [Fintype n] [DecidableEq n] (h0 : MatrixLinearNs996)
    (D : Set (d → ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (hF : ∀ p q, IsMatrixLinearEqPred582 D fun w => F w p q)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : IsMatrixLinearEqPred582 D fun w => f (F w) := by
  have h := (h0 (d → ℂ) d D id).1 (n × n) (fun w k => F w k.1 k.2)
    (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q))
    (fun k => hF k.1 k.2)
  have e : (fun w => f (F w)) = fun w => MvPolynomial.eval (fun k : n × n => F w k.1 k.2)
      (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q)) := by
    funext w
    rw [matrix_sum_eq_lem_128 f (F w)]
    simp [map_sum]
  unfold IsMatrixLinearEqPred582
  rw [e]
  exact h

private lemma complex_analytic_mem_of_submodule_matrix_lem_2 {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (S : Submodule ℂ (Matrix n n ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (w v : d → ℂ)
    (hF : IsAnalyticMatrixMatrixEqPred ℂ F {w}) (hS : ∀ᶠ y in 𝓝 w, F y ∈ S) : convexMeasureDef_96 ℂ F w v ∈ S := by
  refine complex_analytic_mem_of_submodule_matrix_lem S _ fun f hf => ?_
  have hd : ∀ p q, HasFDerivAt (fun y => F y p q) (fderiv ℂ (fun y => F y p q) w) w :=
    fun p q => ((hF p q) w rfl).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y => f (F y))
      (∑ p, ∑ q, f (Matrix.single p q 1) • fderiv ℂ (fun y => F y p q) w) w := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => (hd p q).const_mul (f (Matrix.single p q 1))
    convert h using 1
    funext y
    exact matrix_sum_eq_lem_128 f (F y)
  have witt_subspace_eq_zero_lem_174 : HasFDerivAt (fun y => f (F y)) (0 : (d → ℂ) →L[ℂ] ℂ) w :=
    (hasFDerivAt_const 0 w).congr_of_eventuallyEq (hS.mono fun y hy => hf _ hy)
  have h2 := congrArg (fun L : (d → ℂ) →L[ℂ] ℂ => L v) (hsum.unique witt_subspace_eq_zero_lem_174)
  rw [matrix_sum_eq_lem_128]
  simpa [convexMeasureDef_96] using h2

private lemma submodule_prop_of_matrix_lem_2 {n : Type} [Fintype n] (s : Set (Matrix n n ℂ))
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y - y * x ∈ Submodule.span ℂ s) : IsSubmoduleMatrixMemPred (Submodule.span ℂ s) := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Submodule.span ℂ s, x * y - y * x ∈ Submodule.span ℂ s := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 1
      noncomm_ring
    | smul r y _ hy =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r hy
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => exact h1 x hx y hy
  | zero => simp
  | add x z _ _ hx hz =>
    convert add_mem hx hz using 1
    noncomm_ring
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ r hx

theorem complex_analytic_eq_lem_828 : IsMatrixLinearEqPred500 := by
  intro h0 h1 hA hB hC d n _ _ _ _ c a Δ D h_step_hyp_40584 hc diff_det_eq_of_matrix_lem_6 matrix_linear_le_lem_796 h_eq_hyp_1482
  obtain ⟨hom, h_le_hyp_88, hchain⟩ := hA d n c D h_step_hyp_40584.val_fld_3956 hc diff_det_eq_of_matrix_lem_6
  have h_step_hyp_45128 : ∀ u ∈ Δ, ∑ i, deriv (fun t => a t i) u • artinGaloisDef_26 c i (a u) = 0 := by
    intro u hu
    have e := hchain a u (h_step_hyp_40584.matrix_linear_eq_lem_6810 u hu) (h_step_hyp_40584.maps hu)
    rw [matrix_linear_le_lem_796 u hu, mul_one] at e
    rw [← e]
    ext p q
    have hc1 : (fun t => c (a t) p q) =ᶠ[𝓝 u] fun _ => (1 : Matrix n n ℂ) p q :=
      Filter.eventually_of_mem (h_step_hyp_40584.isOpen.mem_nhds hu) fun t ht => congrFun (congrFun (matrix_linear_le_lem_796 t ht) p) q
    simp only [convexMeasureDef_96, Matrix.of_apply, Matrix.zero_apply]
    rw [hc1.fderiv_eq]
    simp
  obtain ⟨core_arithmetic_eq_lem_20322, hu2, K, μ, hμ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hB d n (artinGaloisDef_26 c) a Δ D h_step_hyp_40584 hom h_eq_hyp_1482
  have core_arithmetic_exists_lem_718 : a core_arithmetic_eq_lem_20322 ∈ D := h_step_hyp_40584.maps hu2
  have hΔ : ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, u ∈ Δ := h_step_hyp_40584.isOpen.mem_nhds hu2
  have h_step_hyp_47996 : ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, ∀ j, artinGaloisDef_26 c j (a u) ∈
      Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i (a core_arithmetic_eq_lem_20322)) := by
    refine hC d n (artinGaloisDef_26 c) a core_arithmetic_eq_lem_20322 K μ (h_step_hyp_40584.matrix_linear_eq_lem_6810 core_arithmetic_eq_lem_20322 hu2)
      (fun i p q => (hom i p q).mono (Set.singleton_subset_iff.2 core_arithmetic_exists_lem_718)) hμ matrix_linear_eq_of_mvpoly_poly_lem_12 ?_
    filter_upwards [hΔ] with u hu
    refine ⟨h_step_hyp_45128 u hu, fun j => ?_⟩
    have matrix_eq_lem_588 := h_le_hyp_88 (a u) (h_step_hyp_40584.maps hu)
    calc ∑ i, deriv (fun t => a t i) u •
          (convexMeasureDef_96 ℂ (artinGaloisDef_26 c j) (a u) (Pi.single i 1) - convexMeasureDef_96 ℂ (artinGaloisDef_26 c i) (a u) (Pi.single j 1))
        = ∑ i, deriv (fun t => a t i) u •
          (artinGaloisDef_26 c i (a u) * artinGaloisDef_26 c j (a u) - artinGaloisDef_26 c j (a u) * artinGaloisDef_26 c i (a u)) :=
          Finset.sum_congr rfl fun i _ => by rw [matrix_eq_lem_588 i j]
      _ = (∑ i, deriv (fun t => a t i) u • artinGaloisDef_26 c i (a u)) * artinGaloisDef_26 c j (a u) -
          artinGaloisDef_26 c j (a u) * ∑ i, deriv (fun t => a t i) u • artinGaloisDef_26 c i (a u) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub, smul_mul_assoc, mul_smul_comm]
      _ = 0 := by rw [h_step_hyp_45128 u hu, zero_mul, mul_zero, sub_zero]
  have core_arithmetic_eq_lem_7230 : ∀ w ∈ D, ∀ j, artinGaloisDef_26 c j w ∈ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i (a core_arithmetic_eq_lem_20322)) := by
    intro w hw j
    refine complex_analytic_mem_of_submodule_matrix_lem _ _ fun f hf => ?_
    refine (h1 d).1 D (fun w => f (artinGaloisDef_26 c j w)) a core_arithmetic_eq_lem_20322 h_step_hyp_40584.val_fld_3956 h_step_hyp_40584.conv.isPreconnected
      (analytic_eq_of_matrix_lem_2 (artinGaloisDef_26 c j) D (hom j) f) (complex_analytic_eq_of_matrix_lem_2 h0 D (artinGaloisDef_26 c j) (h_eq_hyp_1482 j) f)
      (h_step_hyp_40584.ind core_arithmetic_eq_lem_20322 hu2) ?_ w hw
    filter_upwards [h_step_hyp_47996, hΔ] with u hn hu
    exact ⟨h_step_hyp_40584.maps hu, hf _ (hn j)⟩
  have diff_deriv_eq_lem_12 : ∀ i j, convexMeasureDef_96 ℂ (artinGaloisDef_26 c j) (a core_arithmetic_eq_lem_20322) (Pi.single i 1) ∈
      Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c i (a core_arithmetic_eq_lem_20322)) := fun i j =>
    complex_analytic_mem_of_submodule_matrix_lem_2 _ _ _ _ (fun p q => (hom j p q).mono (Set.singleton_subset_iff.2 core_arithmetic_exists_lem_718))
      (Filter.eventually_of_mem (h_step_hyp_40584.val_fld_3956.mem_nhds core_arithmetic_exists_lem_718) fun y hy => core_arithmetic_eq_lem_7230 y hy j)
  refine ⟨core_arithmetic_eq_lem_20322, hu2, h_step_hyp_45128 core_arithmetic_eq_lem_20322 hu2, submodule_prop_of_matrix_lem_2 _ ?_, core_arithmetic_eq_lem_7230⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← h_le_hyp_88 _ core_arithmetic_exists_lem_718 i j]
  exact sub_mem (diff_deriv_eq_lem_12 i j) (diff_deriv_eq_lem_12 j i)

end MatrixLinearNs2372.MatrixLinearNs1428
