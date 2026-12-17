import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix6
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9078.aux_sym_5475

private lemma matrix_sum_eq_of_complex_lem_3 {n : Type} [Fintype n] [DecidableEq n]
    (f : Module.Dual ℂ (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    f M = ∑ p, ∑ q, f (Matrix.single p q 1) * M p q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show Matrix.single p q (M p q) = M p q • Matrix.single p q (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma mem_of_matrix_submodule_lem_2 {n : Type} [Fintype n] (S : Submodule ℂ (Matrix n n ℂ))
    (M : Matrix n n ℂ) (h : ∀ f : Module.Dual ℂ (Matrix n n ℂ), (∀ x ∈ S, f x = 0) → f M = 0) :
    M ∈ S := by
  by_contra hM
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hM inferInstance
  refine hf (h f fun x hx => ?_)
  have hx' : f x ∈ S.map f := Submodule.mem_map_of_mem hx
  rwa [hS, Submodule.mem_bot] at hx'

private lemma complex_of_matrix_lem_52 {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (F : (d → ℂ) → Matrix n n ℂ) (s : Set (d → ℂ)) (hF : matrixDef_329 ℂ F s)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : AnalyticOnNhd ℂ (fun w => f (F w)) s := by
  have e : (fun w => f (F w)) = fun w => ∑ p, ∑ q, f (Matrix.single p q 1) * F w p q :=
    funext fun w => matrix_sum_eq_of_complex_lem_3 f (F w)
  rw [e]
  exact Finset.analyticOnNhd_fun_sum _ fun p _ => Finset.analyticOnNhd_fun_sum _ fun q _ =>
    analyticOnNhd_const.mul (hF p q)

private lemma of_matrix_complex_lem_3 {d n : Type} [Fintype n] [DecidableEq n] (h0 : aux_sym_3759)
    (D : Set (d → ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (hF : ∀ p q, complexDef_202 D fun w => F w p q)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : complexDef_202 D fun w => f (F w) := by
  have h := (h0 (d → ℂ) d D id).1 (n × n) (fun w k => F w k.1 k.2)
    (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q))
    (fun k => hF k.1 k.2)
  have e : (fun w => f (F w)) = fun w => MvPolynomial.eval (fun k : n × n => F w k.1 k.2)
      (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q)) := by
    funext w
    rw [matrix_sum_eq_of_complex_lem_3 f (F w)]
    simp [map_sum]
  unfold complexDef_202
  rw [e]
  exact h

private lemma complex_mem_of_matrix_submodule_lem {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (S : Submodule ℂ (Matrix n n ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (w v : d → ℂ)
    (hF : matrixDef_329 ℂ F {w}) (hS : ∀ᶠ y in 𝓝 w, F y ∈ S) : aux_sym_1133 ℂ F w v ∈ S := by
  refine mem_of_matrix_submodule_lem_2 S _ fun f hf => ?_
  have hd : ∀ p q, HasFDerivAt (fun y => F y p q) (fderiv ℂ (fun y => F y p q) w) w :=
    fun p q => ((hF p q) w rfl).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y => f (F y))
      (∑ p, ∑ q, f (Matrix.single p q 1) • fderiv ℂ (fun y => F y p q) w) w := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => (hd p q).const_mul (f (Matrix.single p q 1))
    convert h using 1
    funext y
    exact matrix_sum_eq_of_complex_lem_3 f (F y)
  have aux_sym_6647 : HasFDerivAt (fun y => f (F y)) (0 : (d → ℂ) →L[ℂ] ℂ) w :=
    (hasFDerivAt_const 0 w).congr_of_eventuallyEq (hS.mono fun y hy => hf _ hy)
  have h2 := congrArg (fun L : (d → ℂ) →L[ℂ] ℂ => L v) (hsum.unique aux_sym_6647)
  rw [matrix_sum_eq_of_complex_lem_3]
  simpa [aux_sym_1133] using h2

private lemma submodule_complex_of_matrix_lem {n : Type} [Fintype n] (s : Set (Matrix n n ℂ))
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y - y * x ∈ Submodule.span ℂ s) : matrixSubmoduleComplexDef_5 (Submodule.span ℂ s) := by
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

theorem aux_lem_26989 : auxDef_4003 := by
  intro h0 h1 hA hB hC d n _ _ _ _ c a Δ D h_step_35866 hc aux_sym_6395 aux_sym_3753 h_step_8598
  obtain ⟨hom, h_step_366, hchain⟩ := hA d n c D h_step_35866.fld_1737 hc aux_sym_6395
  have h_step_39849 : ∀ u ∈ Δ, ∑ i, deriv (fun t => a t i) u • aux_sym_165 c i (a u) = 0 := by
    intro u hu
    have e := hchain a u (h_step_35866.aux_sym_5420 u hu) (h_step_35866.maps hu)
    rw [aux_sym_3753 u hu, mul_one] at e
    rw [← e]
    ext p q
    have hc1 : (fun t => c (a t) p q) =ᶠ[𝓝 u] fun _ => (1 : Matrix n n ℂ) p q :=
      Filter.eventually_of_mem (h_step_35866.isOpen.mem_nhds hu) fun t ht => congrFun (congrFun (aux_sym_3753 t ht) p) q
    simp only [aux_sym_1133, Matrix.of_apply, Matrix.zero_apply]
    rw [hc1.fderiv_eq]
    simp
  obtain ⟨aux_sym_8753, hu2, K, μ, hμ, aux_sym_398⟩ := hB d n (aux_sym_165 c) a Δ D h_step_35866 hom h_step_8598
  have aux_sym_5848 : a aux_sym_8753 ∈ D := h_step_35866.maps hu2
  have hΔ : ∀ᶠ u in 𝓝 aux_sym_8753, u ∈ Δ := h_step_35866.isOpen.mem_nhds hu2
  have h_step_42453 : ∀ᶠ u in 𝓝 aux_sym_8753, ∀ j, aux_sym_165 c j (a u) ∈
      Submodule.span ℂ (Set.range fun i => aux_sym_165 c i (a aux_sym_8753)) := by
    refine hC d n (aux_sym_165 c) a aux_sym_8753 K μ (h_step_35866.aux_sym_5420 aux_sym_8753 hu2)
      (fun i p q => (hom i p q).mono (Set.singleton_subset_iff.2 aux_sym_5848)) hμ aux_sym_398 ?_
    filter_upwards [hΔ] with u hu
    refine ⟨h_step_39849 u hu, fun j => ?_⟩
    have aux_sym_2239 := h_step_366 (a u) (h_step_35866.maps hu)
    calc ∑ i, deriv (fun t => a t i) u •
          (aux_sym_1133 ℂ (aux_sym_165 c j) (a u) (Pi.single i 1) - aux_sym_1133 ℂ (aux_sym_165 c i) (a u) (Pi.single j 1))
        = ∑ i, deriv (fun t => a t i) u •
          (aux_sym_165 c i (a u) * aux_sym_165 c j (a u) - aux_sym_165 c j (a u) * aux_sym_165 c i (a u)) :=
          Finset.sum_congr rfl fun i _ => by rw [aux_sym_2239 i j]
      _ = (∑ i, deriv (fun t => a t i) u • aux_sym_165 c i (a u)) * aux_sym_165 c j (a u) -
          aux_sym_165 c j (a u) * ∑ i, deriv (fun t => a t i) u • aux_sym_165 c i (a u) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub, smul_mul_assoc, mul_smul_comm]
      _ = 0 := by rw [h_step_39849 u hu, zero_mul, mul_zero, sub_zero]
  have aux_sym_3246 : ∀ w ∈ D, ∀ j, aux_sym_165 c j w ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 c i (a aux_sym_8753)) := by
    intro w hw j
    refine mem_of_matrix_submodule_lem_2 _ _ fun f hf => ?_
    refine (h1 d).1 D (fun w => f (aux_sym_165 c j w)) a aux_sym_8753 h_step_35866.fld_1737 h_step_35866.conv.isPreconnected
      (complex_of_matrix_lem_52 (aux_sym_165 c j) D (hom j) f) (of_matrix_complex_lem_3 h0 D (aux_sym_165 c j) (h_step_8598 j) f)
      (h_step_35866.ind aux_sym_8753 hu2) ?_ w hw
    filter_upwards [h_step_42453, hΔ] with u hn hu
    exact ⟨h_step_35866.maps hu, hf _ (hn j)⟩
  have aux_sym_2511 : ∀ i j, aux_sym_1133 ℂ (aux_sym_165 c j) (a aux_sym_8753) (Pi.single i 1) ∈
      Submodule.span ℂ (Set.range fun i => aux_sym_165 c i (a aux_sym_8753)) := fun i j =>
    complex_mem_of_matrix_submodule_lem _ _ _ _ (fun p q => (hom j p q).mono (Set.singleton_subset_iff.2 aux_sym_5848))
      (Filter.eventually_of_mem (h_step_35866.fld_1737.mem_nhds aux_sym_5848) fun y hy => aux_sym_3246 y hy j)
  refine ⟨aux_sym_8753, hu2, h_step_39849 aux_sym_8753 hu2, submodule_complex_of_matrix_lem _ ?_, aux_sym_3246⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← h_step_366 _ aux_sym_5848 i j]
  exact sub_mem (aux_sym_2511 i j) (aux_sym_2511 j i)

end aux_sym_9078.aux_sym_5475
